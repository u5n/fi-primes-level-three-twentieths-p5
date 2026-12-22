import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Exact checks for the FI reduction. The analytic estimates are hypotheses or
   outside this file. No import of a Goldbach theorem is needed. -/
namespace FI4Audit
open Finset

-- Polynomial identity underlying the order-four convolution decomposition.
theorem hbIdentity {A : Type*} [CommRing A] (m z l a : A) (hl : l = a * z) :
    a - (1 - m*z)^4 * a =
      4*m*l - 6*m^2*z*l + 4*m^3*z^2*l - m^4*z^3*l := by
  rw [hl]
  ring

-- Logarithms of at most eight factors. Zeros pad unused places.
theorem blockCover (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i)
    (h0 : (99:ℝ)/100 ≤ ∑ i, x i) (h1 : ∑ i, x i ≤ (101:ℝ)/100)
    (hcap : ∀ i, x i ≤ (452:ℝ)/1000) :
    ∃ i, (10:ℝ)/1000 ≤ x i ∧ x i ≤ (348:ℝ)/1000 := by
  classical
  by_contra! h
  let S := univ.filter (fun i => (348:ℝ)/1000 < x i)
  have hlow : (S.card:ℝ) * (348/1000) ≤ ∑ i, x i := by
    calc
      _ = ∑ _i ∈ S, (348:ℝ)/1000 := by simp
      _ ≤ ∑ i ∈ S, x i := sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn i)
  have hc : S.card ≤ 2 := by
    by_contra! ht
    have h3 : (3:ℝ) ≤ S.card := by exact_mod_cast (show 3 ≤ S.card by omega)
    linarith
  have hcu : (S.card:ℝ) ≤ 2 := by exact_mod_cast hc
  have hupper : (∑ i, x i) ≤ ∑ i, ((10:ℝ)/1000 +
      if i ∈ S then (442:ℝ)/1000 else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with hmem
    · linarith [hcap i]
    · have hs : x i < (10:ℝ)/1000 := by
        by_contra! ht
        exact hmem (mem_filter.mpr ⟨mem_univ _, h i ht⟩)
      linarith
  rw [sum_add_distrib, ← sum_filter, show univ.filter (· ∈ S) = S by ext; simp] at hupper
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hupper
  linarith

theorem margins :
    (549:ℚ)/1000 + 3*(3/20) < 1 ∧
    (1:ℚ)/2 - 3/20 - 348/1000 = 1/500 ∧
    (1499:ℚ)/10000 < 3/20 ∧
    (11:ℚ)/80 - 3/22 = 1/880 ∧
    (11:ℚ)/80 + 7/8*(1/20) = 1/4 - (11/80)/2 := by
  norm_num

-- The dot coordinate stays fixed along a perpendicular line.
theorem movingLine {R : Type*} [CommRing R] (a b x y t : R) :
    a*(x - t*b) + b*(y+t*a) = a*x+b*y ∧
    -b*(x - t*b) + a*(y+t*a) = -b*x+a*y + t*(a^2+b^2) ∧
    (a^2+b^2)*(x^2+y^2) = (a*x+b*y)^2+(-b*x+a*y)^2 := by
  constructor
  · ring
  constructor <;> ring

-- For a unit step, the parameter traverses the full residue ring once.
def affineUnit {R : Type*} [CommRing R] (u : Rˣ) (b : R) : R ≃ R where
  toFun t := b + u.val*t
  invFun y := (↑(u⁻¹) : R)*(y-b)
  left_inv t := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

theorem fibreCount {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (u : Rˣ) (b a l : R) :
    (∑ t : R, if l^2+(b+(↑u:R)*t)^2 = a then (1:ℕ) else 0) =
    ∑ k : R, if l^2+k^2 = a then (1:ℕ) else 0 := by
  exact Equiv.sum_comp (affineUnit u b) (fun k => if l^2+k^2 = a then (1:ℕ) else 0)

-- Average first over units of the coordinate variable, then across the
-- independent rough modulus. A finite identity, with no analytic limit.
theorem splitMean {A B : Type*} [Fintype A] [Fintype B]
    (g : A → ℝ) (f : B → ℝ) :
    (∑ t : A × B, g t.1 * f t.2) = (∑ i, g i) * (∑ j, f j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

def FIP (p : ℕ) : Prop := p.Prime ∧ ∃ u k : ℕ, u.Prime ∧ p = u^2+k^2
def Rough (X n : ℕ) : Prop := 1 < n ∧ Squarefree n ∧
  ∀ q ∈ n.primeFactors, X^2353 ≤ q^100000
noncomputable def fee (X n : ℕ) : ℝ :=
  ∑ q ∈ n.primeFactors, max (1 - Real.log q / (Real.log X * (15673/50000))) 0

theorem badDebit {X n : ℕ} (hX : 1 < X) (hn : 1 < n) (hle : n ≤ X)
    (hs : Squarefree n) (hb : 6 ≤ n.primeFactorsList.length) :
    (6:ℝ) - 50000/15673 ≤ fee X n := by
  have hpos : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hd : 0 < Real.log X * (15673/50000) := by positivity
  have hlog : (∑ q ∈ n.primeFactors, Real.log q) ≤ Real.log X := by
    have hne : ∀ q ∈ n.primeFactors, (q:ℝ) ≠ 0 := by
      intro q hq
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [← Real.log_prod hne, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have hc : 6 ≤ n.primeFactors.card := by
    rw [Nat.primeFactors, List.toFinset_card_of_nodup (hs.nodup_primeFactorsList)]
    exact hb
  have hc' : (6:ℝ) ≤ n.primeFactors.card := by exact_mod_cast hc
  have ratio : (∑ q ∈ n.primeFactors, Real.log q) /
      (Real.log X * (15673/50000)) ≤ 50000/15673 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  unfold fee
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => le_max_left _ _))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at ratio ⊢
  linarith

-- This is a conditional deduction from two finite mass inequalities.
theorem extractP5 (X : ℕ) (hX : 1 < X) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ≤ X ∧ FIP p ∧ Rough X (X-p))
    (hnet : (∑ p ∈ s, fee X (X-p)) < (s.card:ℝ) * (6 - 50000/15673)) :
    ∃ p ≤ X, FIP p ∧ Rough X (X-p) ∧ (X-p).primeFactorsList.length ≤ 5 := by
  by_contra! h
  apply (not_le_of_gt hnet)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨hle,hpFI,hr⟩ := hs p hp
  exact badDebit hX hr.1 (Nat.sub_le X p) hr.2.1 (h p hle hpFI hr)

theorem feeNonneg (X n : ℕ) : 0 ≤ fee X n := by
  exact sum_nonneg (fun _ _ => le_max_right _ _)

-- The mass inequalities have slack for all asymptotic and square-removal
-- errors. The good set is defined by the prime factor list, with multiplicity.
theorem countP5 (X : ℕ) (hX : 1 < X) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ≤ X ∧ FIP p ∧ Rough X (X-p))
    (B : ℝ) (hB : 0 < B)
    (hbase : (238605:ℝ)/10000 * B ≤ s.card)
    (hpen : (∑ p ∈ s, fee X (X-p)) ≤ (66981:ℝ)/1000 * B) :
    (22:ℝ)/1000 * B <
        (s.filter (fun p => (X-p).primeFactorsList.length ≤ 5)).card := by
  let ok := fun p : ℕ => (X-p).primeFactorsList.length ≤ 5
  have hb : (∑ p ∈ s, ((6:ℝ) - 50000/15673)) ≤
      ∑ p ∈ s, (fee X (X-p) + if ok p then (6:ℝ) - 50000/15673 else 0) := by
    apply sum_le_sum
    intro p hp
    split_ifs with hg
    · exact le_add_of_nonneg_left (feeNonneg X (X-p))
    · obtain ⟨_,_,hr⟩ := hs p hp
      simp only [ok] at hg
      rw [add_zero]
      exact badDebit hX hr.1 (Nat.sub_le X p) hr.2.1 (by omega)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
     nsmul_eq_mul] at hb
  change (22:ℝ)/1000 * B < ((s.filter ok).card : ℝ)
  linarith

-- No premise about the cardinality of the good subset is assumed here.
theorem allEvenFromMass (X₀ : ℕ) (B : ℕ → ℝ) (s : ℕ → Finset ℕ)
    (hmass : ∀ X ≥ X₀, Even X → 1 < X ∧ 0 < B X ∧
      (∀ p ∈ s X, p ≤ X ∧ FIP p ∧ Rough X (X-p)) ∧
      (238605:ℝ)/10000 * B X ≤ (s X).card ∧
      (∑ p ∈ s X, fee X (X-p)) ≤ (66981:ℝ)/1000 * B X) :
    ∀ X ≥ X₀, Even X →
      ∃ p ≤ X, FIP p ∧ Rough X (X-p) ∧ (X-p).primeFactorsList.length ≤ 5 := by
  intro X hX he
  obtain ⟨hx,bpos,hs,hb,hp⟩ := hmass X hX he
  have hn := countP5 X hx (s X) hs (B X) bpos hb hp
  have hpos : (0:ℝ) < ((s X).filter
      (fun p => (X-p).primeFactorsList.length ≤ 5)).card := by linarith
  obtain ⟨p,h⟩ := Finset.card_pos.mp (by exact_mod_cast hpos :
    0 < ((s X).filter (fun p => (X-p).primeFactorsList.length ≤ 5)).card)
  obtain ⟨hm,hg⟩ := mem_filter.mp h
  obtain ⟨hle,hfi,hr⟩ := hs p hm
  exact ⟨p,hle,hfi,hr,hg⟩

-- Second-order Mobius identity for the old Type I high block.
theorem mobiusTwo {R : Type*} [CommRing R] (a m z : R) (hz : z*a=1) :
    a - (1-m*z)^2 * a = 2*m-m^2*z := by
  calc
    _ = 2*m*(z*a) - m^2*z*(z*a) := by ring
    _ = _ := by rw [hz]; ring

-- Logarithmic sizes in the collapsed high-block identity. The small
-- auxiliary prime power c is already removed from b.
theorem highCover (u v t : ℝ) (hu : u ≤ 312/1000) (hv : v ≤ 312/1000)
    (hprod : 549/1000 ≤ u+v+t) :
    (1/100 ≤ u ∧ u ≤ 348/1000) ∨
    (1/100 ≤ v ∧ v ≤ 348/1000) ∨ 529/1000 < t := by
  by_cases au : 1/100 ≤ u
  · exact Or.inl ⟨au, by linarith⟩
  by_cases av : 1/100 ≤ v
  · exact Or.inr (Or.inl ⟨av, by linarith⟩)
  exact Or.inr (Or.inr (by linarith))

-- Real and imaginary components obey the same cancellation identity.
theorem transferNonzero {R : Type*} [CommRing R]
    (S S' Z Z' I I' E E' w : R)
    (big : S = Z+I+E) (small : S' = Z'+I'+E') :
    I = (S-w*S') - (Z-w*Z') + w*I' - (E-w*E') := by
  rw [big,small]
  ring

theorem highMargins :
    (5508:ℚ)/10000 - 4/100000 > 549/1000 ∧
    (62204:ℚ)/100000 / 2 < 312/1000 ∧
    (1:ℚ)/2 + 471/2000 + 3/2 * (3/20) = 1921/2000 ∧
    (1:ℚ)/2 + 62208/200000 + 3/2 * (1/100) = 82604/100000 ∧
    (1:ℚ)/2 + 62208/200000 + 1262/1000 * (14971/100000) =
      99997402/100000000 := by norm_num

-- Endpoint of the Vaughan + short-step argument as an open feasibility set.
theorem oldEndpoint (D : ℝ) (hl : 1/8 ≤ D) :
    D < 11/80 ↔ ∃ s α β b : ℝ, 0 < s ∧ s < D ∧ D-s < 1/8 ∧
      1/2 + D-s < α ∧ 0 < β ∧ α+β+3*D < 1 ∧
      D + 7/8*s < b ∧ b < 1/4-D/2 ∧ D+s < α/2 := by
  constructor
  · intro h
    refine ⟨1/20,47/80,11/80-D,(D+7/8*(1/20)+(1/4-D/2))/2,?_⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨s,α,β,b,_,_,_,h1,h2,h3,h4,h5,_⟩
    linarith

-- R=X^r, B=X^b. Constant and log losses are excluded from these
-- leading exponents; margins are before the auxiliary eta losses.
theorem mediumG (r b : ℝ) (hr : r ≤ 3/20) (hb : 3*r/5 ≤ b) :
    1/20 ≤ 1/2 - 3*r ∧ 1/50 ≤ 1/2 - (5*r-3*b) ∧
    4/25 ≤ 1 - (8*r-4*b) := by
  constructor
  · linarith
  constructor <;> linarith

theorem shortG (r b : ℝ) (hr : r ≤ 3/20) (hb : b ≤ 3*r/5) :
    9/100 ≤ 1/2 - (7*r/3+2*b/3) ∧ 1/50 ≤ 1/2 - (2*r+2*b) ∧
    7/100 ≤ 1 - (5*r+2*b) ∧ 1/10 ≤ 1 - 6*r := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

-- Logarithms for the m>H tail of the tensor calculation (m | ss').
theorem shortS (m s H k : ℝ) (hm : m ≤ 2*s) (hH : 15*s/8 + k ≤ H) :
    2*(m-H) - m/8 ≤ -2*k := by linarith

#print axioms oldEndpoint
#print axioms mediumG
#print axioms shortG
#print axioms shortS
#print axioms mobiusTwo
#print axioms highCover
#print axioms transferNonzero
#print axioms highMargins
#print axioms hbIdentity
#print axioms blockCover
#print axioms margins
#print axioms movingLine
#print axioms fibreCount
#print axioms splitMean
#print axioms badDebit
#print axioms extractP5
#print axioms feeNonneg
#print axioms countP5
#print axioms allEvenFromMass
end FI4Audit
