# Squarefree Level of Distribution 3/20 for Fouvry–Iwaniec Primes and Squarefree P5 Representations of Large Even Integers

[Read the paper](FI-Primes-Level-Three-Twentieths-P5-1.0.0.pdf) · [Single-file LaTeX](main.tex) · [Citation](CITATION.cff)

**Haozun Huang** · [ORCID 0009-0001-3656-0400](https://orcid.org/0009-0001-3656-0400) · [u5n](https://github.com/u5n) · Version 1.0.0

The paper studies distinct primes $p=u^2+k^2$ with $u$ prime. A comparison of two congruences on each Gaussian line converts a small-modulus input into a distribution theorem for odd squarefree moduli. In the sieve application the complement is squarefree and has at most five prime factors, each at least $X^{2353/100000}$.

| Result | Quantifiers and inputs |
|---|---|
| Theorem 1.1 | Every level below $3/20$, one common class, a maximum over endpoints inside the sum, fixed divisor weights. Uses [OurGoldbachProofs, Theorem A](https://github.com/OurGoldbachProofs/anon-manuscript/blob/00255403d54522aa41504ee15499d77c47e9b096/12-fouvry-iwaniec-bombieri-vinogradov-and-artin/paper/main.tex) at $1/50$. |
| Theorem 1.2 and Corollary 1.3 | Every sufficiently large even $X$ and every fixed nonzero even shift $p+a$, respectively. The upper sieve also uses the finite-order Hecke input of Section 1.2. The constant is $0.022$ in units of the local product times $M(X)/\log X$, with residue $X$ or $-a$. |
| Theorem 1.4 | Continuous thresholds for the specified single-marker Richert cost, with all three lower endpoints checked on closed boxes. |

## Reproduce the certificates

Python 3.10 or later suffices. From a directory containing the extracted files run

```sh
python -I -B -X utf8 verify.py
```

From the full release directory, with the source ZIP beside the PDF, run

```sh
python -I -B -X utf8 verify.py --require-zip
```

The calculation uses integer and rational arithmetic. It builds the delay tables, evaluates the integrals by Simpson bounds and a separate 38,005-cell midpoint bound, reproduces the partitions in [threshold_boxes.tsv](threshold_boxes.tsv), and checks local congruence identities, convolution coefficients and exponent inequalities. A successful run ends with `PASS`. The inner manifest lists every payload file. The outer manifest additionally covers the ZIP. The program compares every member, its order and the inner manifest without extracting code.

[FI4Audit.lean](FI4Audit.lean) records 19 algebraic, parameter and sieve implications, including the final deduction assuming two mass bounds. The analytic estimates are in the paper. The Python verifier reads this file only for its digest.

## Typeset

Run the following command three times in a separate working copy with a current TeX Live installation. The manuscript includes its bibliography.

```sh
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

## Citation and licensing

Cite by author, year, title and theorem number. The [manuscript](LICENSE-paper.txt) is licensed under CC BY 4.0. The [code and numerical certificate](LICENSE) are licensed under MIT. The paper acknowledges AI assistance in mathematical exploration, drafting and computational checks.
