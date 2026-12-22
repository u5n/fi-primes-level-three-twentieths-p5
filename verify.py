"""Exact numerical certificates for the squarefree level and P5 paper.

Run with Python 3.10+ using only the standard library. In the unpacked
archive use "python -I -B -X utf8 verify.py". In the release directory
append "--require-zip" to authenticate and compare the archive as well.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import argparse
import re

ROOT=Path(__file__).resolve().parent
STEM="FI-Primes-Level-Three-Twentieths-P5-1.1.0"
PDF="01-"+STEM+".pdf"
ARCHIVE="02-"+STEM+"-source.zip"
PAYLOAD=[PDF,"main.tex","verify.py","threshold_boxes.tsv","FI4Audit.lean",
         "LICENSE","LICENSE-paper.txt","CITATION.cff","README.md","SUBMISSION_PACK.md"]
MANIFEST="SHA256SUMS"

U=10**16
N=4096
one=Q(1)
half=Q(1,2)
def check(ok,*what):
    if not ok:raise ArithmeticError(what)
def floor(t):return t.numerator//t.denominator
def ceil(t):return -floor(-t)
def fmt(t,n=9):
    m=10**n
    def fixed(i):
        return ('-' if i<0 else '')+str(abs(i)//m)+'.'+str(abs(i)%m).zfill(n)
    return '['+fixed(floor(t*m))+','+fixed(ceil(t*m))+']'
def down(x):return Q(floor(x*U),U)
def up(x):return Q(ceil(x*U),U)
def logunit(a,b):
    # 1<=a/b<=2. Scale the powers of (a-b)/(a+b) down after each product.
    x=(a-b)*U//(a+b)
    v=x
    s=0
    for j in range(1,41,2):
        s+=v//j
        v=v*x*x//(U*U)
    # power error <3 ulps per step, 20 terms, log tail <1 ulp.
    return 2*s
LOG2=logunit(2,1)
@lru_cache(maxsize=120000)
def loglo(t):
    a,b=t.numerator,t.denominator
    check(a>0 and b>0,'log',t)
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b:a*=2;k-=1
    check(b<=a<2*b)
    return Q(logunit(a,b)+k*LOG2+min(0,k)*200,U)
def loghi(t):return -loglo(1/Q(t))
def Kbounds():
    # Euler-Maclaurin with first omitted term at n=1000
    m=1000
    H=sum(Q(1,k) for k in range(1,m+1))
    lo=down(H-loghi(Q(m))-Q(1,2*m)+Q(1,12*m*m)-Q(1,120*m**4))
    hi=up(H-loglo(Q(m))-Q(1,2*m)+Q(1,12*m*m))
    check(0<lo<hi<1)
    S=lambda t:sum(t**j/factorial(j) for j in range(21))
    return down(2*S(lo)),up(2*S(hi)+Q(4,factorial(21)))
KL,KH=Kbounds()
check(Q('3.56214')<KL<KH<Q('3.56215'))

# J=sF/K and j=sf/K. Endpoints in units U; mesh 1/N.
def delay(sign):
    J=[U]*(8*N+1)
    j=[0]*(8*N+1)
    err=ceil(Q(U,6*N**3))
    def step(Y,X,i):
        a=i-N
        # trapezoidal increment, |second derivative of integrand|<=2
        delta=(X[a-1]//(a-1)+X[a]//a)//2
        Y[i]=Y[i-1]+delta+(err+2 if sign>0 else -err)
    for i in range(2*N+1,8*N+1):
        step(j,J,i)
        if i>3*N:step(J,j,i)
    return J,j
JL,jL=delay(-1)
JH,jH=delay(1)
def interp(X,s,direction):
    check(1<=s<=8,'delay',s)
    u=N*s
    i=floor(u)
    if u==i:return Q(X[i],U)
    v=((i+1-u)*X[i]+(u-i)*X[i+1])/U
    return v+direction*Q(1,8*N*N)  # |J''|,|j''|<=1, on each open unit
def fl(s):return down(KL*interp(jL,s,-1)/s)
def fh(s):return min(one,up(KH*interp(jH,s,1)/s))
def Fl(s):return down(KL*interp(JL,s,-1)/s) if s>3 else down(KL/s)
def Fh(s):return up(KH*interp(JH,s,1)/s) if s>3 else up(KH/s)

def primes(n):
    return [k for k in range(2,n+1) if all(k%d for d in range(2,isqrt(k)+1))]

def correction(s,u0,top):
    # int_3^u0 (J-1)/u and int_3^u0 (J-1)/(s-u).
    if u0<=3:return Q(0),Q(0)
    step=N//64
    table=JH if top else JL
    sn,sd=s.numerator,s.denominator
    a=b=0
    n=floor((u0-3)*64/2)*2
    start=3*N
    if n:
        for i in range(n+1):
            k=start+i*step
            c=1 if i==0 or i==n else 4 if i%2 else 2
            w=(table[k]-U)*N
            a+=c*(w//k+int(top))
            b+=c*(w*sd//(N*sn-k*sd)+int(top))
    x,y=Q(a,192*U),Q(b,192*U)
    L=3+Q(n,64)
    if L<u0:
        for u,c in ((L,1),((L+u0)/2,4),(u0,1)):
            v=(interp(table,u,1 if top else -1)-1)*(u0-L)*c/6
            x+=v/u
            y+=v/(s-u)
    error=(u0-3)*Q(288,180*64**4)
    if top:return up(x+error),up(y+error)
    return down(x-error),down(y-error)

def make_cost(D,z,h,top):
    K=KH if top else KL
    b=half-2*z
    s=D/z
    c=K*z
    check(0<c<1 and z<=h<D and (D>=b or h<b))
    W=(D-c*b)/(1-c) if D<b else D
    check(W>0)
    cut=D-c if s>8 else D-3*z
    # below cut the ray cap exceeds 2, the initial sieve cap is <=K/3 or 1.
    check(W>=cut)
    if s>8:
        check(not top)
        f=one
        A0=B0=Q(0)
    else:
        f=fl(s) if top else fh(s)
        i,j=correction(s,s-h/z,top)
        A0=K*(i+j)/s
        B0=c*i
    def integral(Y,upper):
        check(h<=Y<max(D,b))
        lg=loghi if upper else loglo
        a=A0
        v=B0
        l=h
        if s>8 and l<cut:
            k=min(cut,Y)
            a+=lg(k/l)
            v+=k-l
            l=k
        else:check(Y>=cut or h>=cut)
        if l<min(Y,W):
            k=min(Y,W)
            a+=c/D*lg(k*(D-l)/(l*(D-k)))
            v+=c*lg((D-l)/(D-k))
            l=k
        if l<Y:
            a+=lg(Y*(b-l)/(l*(b-Y)))/b
            v+=lg((b-l)/(b-Y))
        return a,v
    return f,integral,W

def excluded_box(k,D,z,h):
    # The cost at the left endpoint dominates the margin on the entire box
    # after dropping [z,h]. A tangent bounds all Y, even between bisection sites.
    f0,I,_=make_cost(D,z,h,False)
    m=k+1
    l=one/m
    r=max(D,half-2*z)
    check(KL/KH>2*r)
    check(h<l)
    if r<=l:return True
    c=m*f0
    a,_=I(l,False)
    if a>=c:return True
    for _ in range(15):
        y=(l+r)/2
        if I(y,False)[0]<c:l=y
        else:r=y
    y=(l+r)/2
    a,_=I(y,False)
    _,v=I(y,True)
    # The surrogate uses KL and its *actual* delayed J. Use a separate
    # upper bound for B and for A in the tangent slope.
    # The two envelopes have identical slopes in the tail, up to the
    # constant correction interval (or use a coarser global bound).
    if D/z<=8:
        _,Ihi,_=make_cost(D,z,h,True)
        ah,v=Ihi(y,True)
    else:
        ah=I(y,True)[0]
    R=max(abs(c-a),abs(c-ah))
    return (c-a)*y+v-f0+R*R/4<0

def barrier(k,D):
    # for z<=.003, H>=1, f<=1 and 1/Y+log(Y/z)-1+z/Y>6.
    check(1+loglo(half/Q('.003'))>6)
    st=[(Q('.003'),D/2)]
    total=depth=0
    boxes=[]
    while st:
        l,r=st.pop()
        if r*8<=l*9 and excluded_box(k,D,l,r):
            boxes.append((l,r))
            total+=1
            depth=max(depth,r.denominator.bit_length())
        else:
            check(r-l>Q(1,10**10),'cannot exclude',k,l,r)
            m=(l+r)/2
            st.extend([(m,r),(l,m)])
    boxes.sort()
    check(boxes[0][0]==Q('.003') and boxes[-1][1]==D/2)
    check(all(a<b for a,b in boxes) and all(b==c for (a,b),(c,d) in zip(boxes,boxes[1:])))
    print('  excluded continuous Z,Y; boxes',total,'denominator bits <=',depth)
    return boxes

def witness(k,D,z,Y):
    f0,I,W=make_cost(D,z,z,True)
    _,Ilo,_=make_cost(D,z,z,False)
    check(2*z<D and max(z,one/(k+1))<Y<max(D,half-2*z))
    # An upper bound on A-B/Y needs opposite enclosures including the J correction.
    a,v=I(Y,True)[0],Ilo(Y,False)[1]
    threshold=1/Y+(a-v/Y)/f0
    check(threshold<k+1,'witness',k,threshold)
    print('  positive P',k,'level',D,'Z',z,'Y',Y,'W',fmt(min(W,Y)),
          'threshold upper',fmt(threshold),'gap lower',fmt(k+1-threshold))
    return threshold,W

def direct_midpoint(D,z,y,w):
    """Independent positive-end quadrature. No W optimization or Simpson rule."""
    b=half-2*z
    check(z<w<D-z and w<y<b and b-y>Q(1,8))
    check(z>Q(1,43) and D/z<7 and KH<4)
    # On direct pieces H=K*J(u)/u, u=(D-t)/z>=1.
    # H<=4, |H'|<=8/z, |H''|<=20/z^2. Ray <=8,64,1024 resp.
    # In either case |[(1/t-1/y)H]''| <= 60*43^3.
    h2=60*43**3
    cuts=sorted({z,w,y}|{D-i*z for i in range(1,8) if z<D-i*z<w})
    total=0
    cells=0
    for a,b1 in zip(cuts,cuts[1:]):
        n=ceil((b1-a)*2**17)
        width=(b1-a)/n
        cell_sum=0
        for k in range(n):
            t=a+(k+half)*width
            H=Fh((D-t)/z) if b1<=w else 1/(b-t)
            cell_sum+=ceil(U*(1/t-1/y)*H)
        total+=width*Q(cell_sum,U)+h2*n*width**3/24
        cells+=n
    f=fl(D/z)
    check(total<(6-1/y)*f)
    check(cells==(38005 if D==Q('.1499') else 38007))
    print('midpoint pieces',len(cuts)-1,'cells',cells,'W fixed',w,
          'independent threshold <=',fmt(1/y+total/f))
    return 2*f/(KH*z),2*total/(KL*z)

def block_checks():
    d,hi,lo,cap,cut=map(Q,('.15','.348','.01','.452','.451'))
    check(3*hi>Q('1.01') and 2*cap+6*lo<Q('.99') and half/2<cut<cap)
    check(1-cut+3*d==Q('.999') and half-d-hi==Q('.002'))
    check(Q('.01')<Q(1,50) and d<half*Q('.31'))
    check(half+hi+d==Q('.998') and half+(1-cut)/2+3*d/2==Q('.9995'))
    check(Q('.451')-Q('.45')==Q('.001') and Q('.5')-hi-d>0)
    print('HB4: no eligible factor gives <=.964 or >=1.044; K gap',half-hi-d,
          'off-zero exponent',half+(1-cut)/2+3*d/2,'line error',half+hi+d)
    oldD,small,oldT,alpha,beta=map(Q,('.14971','.01','.5508','.62204','.00004'))
    check(oldT-beta>Q('.549') and alpha/2<Q('.312')<hi)
    check(oldT-beta-2*lo>Q('.529') and oldT+3*oldD==Q('.99993'))
    check((1+Q('.471')+3*d)/2==Q('.9605'))
    check((1+alpha+beta+3*small)/2==Q('.82604'))
    print('Vaughan high block log-saving comparison: new off-zero exponent',
          (1+Q('.471')+3*d)/2,'original small-modulus exponent',(1+alpha+beta+3*small)/2)
    # Integer convolution tests on every n up to a nonsquare cutoff.
    capN=8191
    root=isqrt(capN)
    mu=[0]*(capN+1)
    mu[1]=1
    for j in range(1,capN+1):
        for m in range(j+j,capN+1,j):
            mu[m]-=mu[j]
    prod=[0]*(capN+1)
    for u in range(1,root+1):
        for v in range(1,root+1):
            for m in range(u*v,capN+1,u*v):
                prod[m]+=mu[u]*mu[v]
    check(all(mu[j]==2*(mu[j] if j<=root else 0)-prod[j] for j in range(1,capN+1)))
    print('second-order Mobius identity for n=1..',capN)
    hb_test(mu,capN)
    # Polynomial relations in the short-direction estimate.
    check(21+Q(100,1000)-10*Q(32,15)==-Q(7,30))
    check(Q(32,15)-2==Q(2,15) and 11*10//2==55)
    from math import gcd
    tests=0
    for p in primes(53)[1:]:
        chi=1 if p%4==1 else -1
        for a in range(1,p):
            counts=[sum((v*v+u*u-a)%p==0 for v in range(p)) for u in range(p)]
            symbol=1 if pow(a,(p-1)//2,p)==1 else -1
            check(sum(counts[1:])==p-chi-1-symbol)
            check(sum(counts)==p-chi and max(counts)<=2)
            tests+=1
    # Check the affine lifting multiplicities including u sharing primes with r.
    for u,r,s in [(1,1,1),(1,3,5),(3,3,35),(6,15,7),(4,1,15),(5,15,7)]:
        check(gcd(u*r,s)==1)
        for nv in (1,2,13,17):
            if gcd(nv,r*s)>1:continue
            for a in (1,2,11):
                for ell in range(1,10):
                    roots=sum((ell**2+k*k-a)%s==0 for k in range(s))
                    for j in range(u*r):
                        k=ell*7+j*nv
                        if (ell**2+k*k-a)%r:continue
                        check(sum((ell**2+(k+h*u*r*nv)**2-a)%(r*s)==0
                                  for h in range(s))==roots)
                        tests+=1
    print('local conic means and affine class-lifting tests',tests)
    z,y=Q('.02353'),Q('.31346')
    for D,w,c in [(Q('.14971'),Q('.12196'),Q('.000378')),
                  (Q('.1499'),Q('.12217'),Q('.0225'))]:
        check(D<d)
        score,W=witness(5,D,z,y)
        f=fl(D/z)
        lower=2*f/(KH*z)*(6-score)/(6-1/y)
        check(lower>c and D-3*z<w<W<y<half-2*z)
        base,pen=direct_midpoint(D,z,y,w)
        print('P5 normalized main lower',fmt(lower),'midpoint base >=',fmt(base),
              'fee <=',fmt(pen),'net >=',fmt(base-pen/(6-1/y)))
        if D==Q('.1499'):
            # The crossing is decreasing in K here. Enclose both endpoints.
            for k0 in (KL, KH):
                cut=(D-k0*z*(half-2*z))/(1-k0*z)
                check(Q('.122176289')<=cut<=Q('.122176290'))
            B,P=Q('23.8605'),Q('66.981')
            check(base>Q('23.86059')>B and pen<Q('66.98032')<P)
            check(B-P/(6-1/y)==Q(487743,22019000)>Q('.022'))
            print('Two-mass bounds',B,P,'net',B-P/(6-1/y))


def hb_test(mu,N0):
    """Fourth convolution and the primes of the logarithmic identity.

    If M=mu restricted at floor(N0^(1/4)), G=M*1, the integer
    coefficients of 4G-6G^2+4G^3-G^4 must equal delta for n<=N0.
    Convolution with Lambda gives every prime-log coefficient at once.
    """
    L0=isqrt(isqrt(N0))
    check(L0**4<=N0<(L0+1)**4)
    G=[0]*(N0+1)
    for j in range(1,L0+1):
        for n in range(j,N0+1,j):
            G[n]+=mu[j]
    power=[0]*(N0+1)
    power[1]=1
    data=[0]*(N0+1)
    for w in (4,-6,4,-1):
        h=[0]*(N0+1)
        for j in range(1,N0+1):
            if not G[j]:
                continue
            for i in range(1,N0//j+1):
                h[i*j]+=power[i]*G[j]
        power=h
        for n in range(1,N0+1):
            data[n]+=w*h[n]
    check(data[1]==1 and all(x==0 for x in data[2:]))
    print("Fourth-order convolution coefficients correct on 1..",N0)

def geometry():
    R=Q(3,20)
    b=Q(3,5)
    eta=Q(1,10**8)
    check(Q('.005')*4/3-eta*4/3>Q('.006') and Q('.006')*167>=1)
    check(R*Q(10,3)==half and Q(10,3)-2*b==Q(32,15))
    check(Q('.01')/2==Q('.005') and 1-half==half)
    # The first two margins are exponents in R rather than X.
    gaps={
        "determinant_R":10*(Q(32,15)-167*eta/4)-21-Q(100,1000),
        "extension_R":Q(32,15)-2-167*eta*5/4,
        "rank":half-3*R,
        "centres_line":half-(5-3*b)*R,
        "centres_volume":1-(8-4*b)*R,
        "slope_compatibility":half-3*R,
        "separation":half-(Q(7,3)+Q(2,3)*b)*R,
        "preimages":half-(2+b)*R,
        "kernel":half-(2+2*b)*R,
        "overlap1":1-(5+2*b)*R,
        "overlap2":1-6*R,
        "mask_boxes":Q(1,4)-3*R/2,
    }
    for k,v in gaps.items():
        check(v>1000*eta,k,v)
    check(sum(range(11))+sum(range(10))==100)
    check(half+Q('.348')+R==Q('.998'))
    print("Direction margins",", ".join(k+"="+str(v) for k,v in gaps.items()))
    from collections import Counter
    classes=0
    for p in primes(43)[1:]:
        fibre=[[] for _ in range(p)]
        for i in range(p):
            for j in range(p):
                fibre[(i*i+j*j)%p].append((i,j))
        for V in fibre[1:]:
            c=Counter(((x-u)%p,(y-v)%p) for x,y in V for u,v in V)
            del c[0,0]
            check(max(c.values())<=2)
            classes+=len(c)
    print("Nonzero conic differences in finite tests",classes)
    # The sign of the additive shift in the singular series matters.
    def local(p,a):
        if a%p==0:
            return Q(0)
        chi=1 if p%4==1 else -1
        leg=1 if pow(a,(p-1)//2,p)==1 else -1
        return Q(p-1-chi-leg,(p-1)*(p-1-chi))
    check(local(3,-2)==Q(1,3) and local(3,2)==Q(2,3))
    for p in primes(31)[1:]:
        values=[(u*u+v*v)%p for u in range(1,p) for v in range(p)
                if (u*u+v*v)%p]
        for a in range(p):
            check(Q(values.count((-a)%p),len(values))==local(p,-a))
    print("Conditional local densities for shifts checked at odd primes <=31")

def all_thresholds():
    result=["k\tlevel\tleft_Z\tright_Z"]
    print("K interval",KL,KH)
    for k,d,e,z,y,ub,n in [
            (5,'.14970','.14971','.02353','.31346','5.999955405',468),
            (4,'.23846','.23847','.03856','.31924','4.999924287',1020),
            (3,'.353214','.35322','.06898','.34824','3.999961797',1197)]:
        D,Dp,z,y,ub=map(Q,(d,e,z,y,ub))
        score,_=witness(k,Dp,z,y)
        check(score<ub<k+1 and D<Dp)
        boxes=barrier(k,D)
        check(len(boxes)==n)
        result.extend(f"{k}\t{D}\t{a}\t{b}" for a,b in boxes)
        print("D_"+str(k),"inside",d,e)
    return "\n".join(result)+"\n"

def hashes(path):
    entries={}
    for line in path.read_text(encoding="ascii").splitlines():
        m=re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_.-]+)",line)
        check(m is not None,"malformed digest",line)
        digest,name=m.groups()
        check(name not in entries and name in PAYLOAD+[ARCHIVE],"unexpected entry",name)
        entries[name]=digest
    return entries

def check_files(require):
    values=hashes(ROOT/MANIFEST)
    has_archive=(ROOT/ARCHIVE).is_file()
    if require:
        check(has_archive,"pass --require-zip in the release directory with its archive")
    check(set(values)==set(PAYLOAD+([ARCHIVE] if has_archive else [])),"manifest contents")
    for name,expected in values.items():
        f=ROOT/name
        check(f.is_file() and not f.is_symlink(),"missing or linked",name)
        check(sha256(f.read_bytes()).hexdigest()==expected,"digest mismatch",name)
    if has_archive:
        with ZipFile(ROOT/ARCHIVE) as z:
            check(z.namelist()==PAYLOAD+[MANIFEST],"ZIP order or membership")
            check(z.testzip() is None,"ZIP CRC")
            for name in PAYLOAD:
                check(z.read(name)==(ROOT/name).read_bytes(),"different ZIP member",name)
            inner="".join(f"{values[name]}  {name}\n" for name in PAYLOAD)
            check(z.read(MANIFEST)==inner.encode("ascii"),"inner manifest")
    print("SHA-256 OK for",len(values),"files, ZIP present:",has_archive)
    text=(ROOT/"main.tex").read_text(encoding="utf8")
    check(r"\begin{thebibliography}" in text and r"\end{document}" in text)
    check(not re.search(r"\\(?:input|include|includegraphics|bibliography)\s*[{[]",text))
    check((ROOT/PDF).read_bytes().startswith(b"%PDF-"))
    check(sha256((ROOT/"FI4Audit.lean").read_bytes()).hexdigest()==
          "93ab9d5320a056f217ca5b8e40fe636f0f908579244b844a305553cb3491a1bc","source file differs from frozen copy")

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-zip",action="store_true",help="require the source archive beside the PDF")
    args=parser.parse_args()
    check_files(args.require_zip)
    geometry()
    block_checks()
    table=all_thresholds().encode("ascii")
    check(table==(ROOT/"threshold_boxes.tsv").read_bytes(),"partition record differs")
    print("PASS: interval sums, 2685 closed boxes, algebra and release integrity")

if __name__=="__main__":
    main()
