-- Prove2me | solution 1 for P06MomentAllBudgetTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:16:03.631617+00:00
-- url     : https://prove2.me/submissions/e09350a1-c754-4b60-90c7-c139c7bac469

module
public import Definitions.hex_6e.hex_ca.Def_P06MomentAllBudget
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option Elab.async false

-- Source: MomentDiscreteFourier.lean

/-! Algebraic finite Fourier cancellation underlying the full-mass Chebyshev
moment calculation. These sums do not by themselves establish any integral or
optimizer statement. -/

namespace TwelveSeats.MomentDiscreteFourier
open Finset

variable {R : Type*} [CommRing R] [IsDomain R]

theorem primitive_nontrivial_geometric_sum {n a : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (ha : 0 < a) (han : a < n) :
    ∑ j ∈ range n, (ζ ^ a) ^ j = 0 := by
  have hne : ζ ^ a ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt ha) han
  have hpow : (ζ ^ a) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hne.symm) ?_
  rw [mul_neg_geom_sum, hpow, sub_self]

/-- Expand the Fourier moment into geometric sums, without requiring a root
of unity or any inequality between the two parameters. -/
theorem weighted_binomial_root_expansion (n s : ℕ) (ζ : R) :
    (∑ j ∈ range (2*n), (ζ^(n-s))^j * (1 + (ζ^2)^j)^s) =
    ∑ r ∈ range (s+1), (s.choose r : R) *
      ∑ j ∈ range (2*n), (ζ^(n-s+2*r))^j := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [add_comm, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [one_pow, mul_one]
  have hcombine :
      (ζ ^ (n-s)) ^ j * ((ζ ^ 2) ^ j) ^ r =
        (ζ ^ (n-s+2*r)) ^ j := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  calc
    (ζ ^ (n-s)) ^ j * (((ζ ^ 2) ^ j) ^ r * (s.choose r : R)) =
        (s.choose r : R) *
          ((ζ ^ (n-s)) ^ j * ((ζ ^ 2) ^ j) ^ r) := by ring
    _ = (s.choose r : R) * (ζ ^ (n-s+2*r)) ^ j := by rw [hcombine]

/-- For 0 ≤ s < n, the alternating, cos-power-type Fourier sum is zero.
No trigonometric or integral identification is assumed in this lemma. -/
theorem truncated_chebyshev_root_sum {n s : ℕ} (hs : s < n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ (2*n)) :
    ∑ j ∈ range (2*n), (ζ^(n-s))^j * (1 + (ζ^2)^j)^s = 0 := by
  classical
  rw [weighted_binomial_root_expansion]
  apply Finset.sum_eq_zero
  intro r hr
  have hr' : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have ha : 0 < n-s+2*r := by omega
  have hb : n-s+2*r < 2*n := by omega
  rw [primitive_nontrivial_geometric_sum hζ ha hb, mul_zero]

/-- At the first non-vanishing order only the two extreme binomial terms
survive the unit-root filter. -/
theorem endpoint_chebyshev_root_sum {n : ℕ} (hn : 0 < n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ (2*n)) :
    ∑ j ∈ range (2*n), (1 + (ζ^2)^j)^n = 4 * (n : R) := by
  classical
  have hexpand :
      (∑ j ∈ range (2*n), (1 + (ζ^2)^j)^n) =
      ∑ r ∈ range (n+1), (n.choose r : R) *
        ∑ j ∈ range (2*n), (ζ^(2*r))^j := by
    simpa using weighted_binomial_root_expansion n n ζ
  rw [hexpand]
  have hterms : ∀ r ∈ range (n+1),
      (n.choose r : R) * (∑ j ∈ range (2*n), (ζ^(2*r))^j) =
        (if r = 0 then (2*n : R) else 0) +
          (if r = n then (2*n : R) else 0) := by
    intro r hr
    have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases h0 : r = 0
    · subst r
      simp [hn.ne', Ne.symm hn.ne']
    by_cases h1 : r = n
    · subst r
      simp [hζ.pow_eq_one, hn.ne', Ne.symm hn.ne']
    have hrpos : 0 < 2*r := by omega
    have hrlt : 2*r < 2*n := by omega
    rw [primitive_nontrivial_geometric_sum hζ hrpos hrlt, mul_zero]
    simp [h0, h1]
  calc
    (∑ r ∈ range (n+1), (n.choose r : R) *
        ∑ j ∈ range (2*n), (ζ^(2*r))^j) =
      ∑ r ∈ range (n+1),
        ((if r = 0 then (2*n : R) else 0) +
          (if r = n then (2*n : R) else 0)) :=
      Finset.sum_congr rfl hterms
    _ = 4 * (n : R) := by
      simp [Finset.sum_add_distrib]
      ring

/-- The half-period of a primitive even-order root is minus one. -/
theorem primitive_half_period {n : ℕ} (hn : 0 < n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ (2*n)) : ζ^n = -1 := by
  have hne : ζ^n ≠ 1 :=
    hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hn) (by omega)
  have hsq : (ζ^n)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, hζ.pow_eq_one]
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

/-- An algebraic bridge from the unit-root expression to alternating powers
of samples satisfying `1 + ζ^(2j) = ζ^j * (2c)`. -/
theorem root_expression_eq_alternating {n s j : ℕ} (hs : s ≤ n)
    {ζ c : R} (hhalf : ζ^n = -1)
    (hprod : 1 + (ζ^2)^j = (ζ^j) * (2*c)) :
    (ζ^(n-s))^j * (1 + (ζ^2)^j)^s = (-1:R)^j * (2*c)^s := by
  rw [hprod, mul_pow, ← mul_assoc]
  have hfactor : (ζ^(n-s))^j * (ζ^j)^s = (ζ^n)^j := by
    calc
      (ζ^(n-s))^j * (ζ^j)^s =
          (ζ^(n-s))^j * (ζ^s)^j := by
        congr 1
        simp only [← pow_mul]
        congr 1
        ring
      _ = (ζ^((n-s)+s))^j := by rw [pow_add, mul_pow]
      _ = (ζ^n)^j := by rw [Nat.sub_add_cancel hs]
  rw [hfactor, hhalf]

/-- Lower-order alternating sample sums vanish under the explicit root and
sample identities. Identifying a sample with a cosine is a separate step. -/
theorem alternating_sample_sum_zero {n s : ℕ} (hs : s < n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ (2*n)) (hhalf : ζ^n = -1)
    (c : ℕ → R) (hprod : ∀ j, 1 + (ζ^2)^j = (ζ^j) * (2*c j)) :
    ∑ j ∈ range (2*n), (-1:R)^j * (2*c j)^s = 0 := by
  rw [← truncated_chebyshev_root_sum hs hζ]
  apply Finset.sum_congr rfl
  intro j hj
  exact (root_expression_eq_alternating (Nat.le_of_lt hs) hhalf (hprod j)).symm

/-- At the first nonzero order the alternating sample sum is exactly `4n`. -/
theorem alternating_sample_sum_endpoint {n : ℕ} (hn : 0 < n) {ζ : R}
    (hζ : IsPrimitiveRoot ζ (2*n)) (hhalf : ζ^n = -1)
    (c : ℕ → R) (hprod : ∀ j, 1 + (ζ^2)^j = (ζ^j) * (2*c j)) :
    ∑ j ∈ range (2*n), (-1:R)^j * (2*c j)^n = 4 * (n : R) := by
  rw [← endpoint_chebyshev_root_sum hn hζ]
  apply Finset.sum_congr rfl
  intro j hj
  simpa using (root_expression_eq_alternating (n := n) (s := n)
    (j := j) (le_refl n) hhalf (hprod j)).symm


end TwelveSeats.MomentDiscreteFourier

-- Source: MomentCosineSums.lean

/-! Complex-root representation of the alternating cosine samples needed for
the full-mass moment calculation. This file does not assert the integral
identity or optimality. -/

noncomputable section
namespace TwelveSeats.MomentCosineSums
open Finset TwelveSeats.MomentDiscreteFourier

def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2*n))
def angle (n j : ℕ) : ℝ := Real.pi * j / n

theorem root_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) (2*n) := by
  unfold root
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    Complex.isPrimitiveRoot_exp (2*n) (by omega)

theorem euler_quadratic (x : ℝ) :
    1 + (Complex.exp ((x : ℂ) * Complex.I))^2 =
      Complex.exp ((x : ℂ) * Complex.I) * (2 * (Real.cos x : ℂ)) := by
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, pow_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq x]

theorem root_pow_angle {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (root n)^j = Complex.exp ((angle n j : ℂ) * Complex.I) := by
  unfold root angle
  rw [← Complex.exp_nat_mul]
  congr 1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  push_cast
  field_simp
  <;> ring

theorem root_cosine_identity {n : ℕ} (hn : 0 < n) (j : ℕ) :
    1 + ((root n)^2)^j = (root n)^j * (2 * (Real.cos (angle n j) : ℂ)) := by
  have hpow : ((root n)^2)^j = ((root n)^j)^2 := by
    simp only [← pow_mul]
    congr 1
    ring
  rw [hpow, root_pow_angle hn j]
  exact euler_quadratic _

/-- The full-period alternating cosine sums vanish below order n. -/
theorem alternating_cosine_power_sum_zero {n s : ℕ} (hn : 0 < n) (hs : s < n) :
    ∑ j ∈ range (2*n),
      (-1:ℝ)^j * (2*Real.cos (angle n j))^s = 0 := by
  have hζ := root_primitive hn
  have hcomplex :=
    alternating_sample_sum_zero hs hζ (primitive_half_period hn hζ)
      (fun j => (Real.cos (angle n j) : ℂ)) (root_cosine_identity hn)
  exact_mod_cast hcomplex

/-- At order n, the full-period alternating cosine sum is exactly 4n. -/
theorem alternating_cosine_power_sum_endpoint {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range (2*n),
      (-1:ℝ)^j * (2*Real.cos (angle n j))^n = 4*(n:ℝ) := by
  have hζ := root_primitive hn
  have hcomplex :=
    alternating_sample_sum_endpoint hn hζ (primitive_half_period hn hζ)
      (fun j => (Real.cos (angle n j) : ℂ)) (root_cosine_identity hn)
  exact_mod_cast hcomplex

end TwelveSeats.MomentCosineSums
end

-- Source: MomentCosineCells.lean

/-! Inverse-cosine coordinates for the open Chebyshev partition cells. -/

noncomputable section
namespace TwelveSeats.MomentCosineCells

open TwelveSeats.MomentCosineSums

def partitionPoint (n j : ℕ) : ℝ := Real.cos (angle n j)

theorem arccos_cell {n j : ℕ} (hn : 0 < n) (hj : j < n) (x : ℝ)
    (hx : x ∈ Set.uIoo (partitionPoint n j) (partitionPoint n (j+1))) :
    x ∈ Set.Icc (-1:ℝ) 1 ∧
      0 < Real.arccos x ∧ Real.arccos x < Real.pi ∧
      (j:ℝ) * Real.pi < (n:ℝ) * Real.arccos x ∧
      (n:ℝ) * Real.arccos x < ((j+1:ℕ):ℝ) * Real.pi := by
  let α := angle n j
  let β := angle n (j+1)
  have hjn : j+1 ≤ n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hα0 : 0 ≤ α := by
    dsimp [α, angle]
    positivity
  have hβ0 : 0 ≤ β := by
    dsimp [β, angle]
    positivity
  have hαπ : α ≤ Real.pi := by
    dsimp [α, angle]
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt hj)
    rw [div_le_iff₀ hnR]
    exact mul_le_mul_of_nonneg_left hj' Real.pi_pos.le
  have hβπ : β ≤ Real.pi := by
    dsimp [β, angle]
    have hj' : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hjn
    rw [div_le_iff₀ hnR]
    exact mul_le_mul_of_nonneg_left hj' Real.pi_pos.le

  have hαβ : α < β := by
    dsimp [α, β, angle]
    have hj' : (j:ℝ) < ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self j
    rw [div_lt_div_iff_of_pos_right hnR]
    exact mul_lt_mul_of_pos_left hj' Real.pi_pos
  have hcos : Real.cos β < Real.cos α := by
    by_contra h
    have hle : Real.cos α ≤ Real.cos β := le_of_not_gt h
    rcases lt_or_eq_of_le hle with hlt | heq
    · have harc := Real.arccos_lt_arccos
        (Real.neg_one_le_cos α) hlt (Real.cos_le_one β)
      rw [Real.arccos_cos hα0 hαπ, Real.arccos_cos hβ0 hβπ] at harc
      linarith
    · have harc := congrArg Real.arccos heq
      rw [Real.arccos_cos hα0 hαπ, Real.arccos_cos hβ0 hβπ] at harc
      linarith
  have hx' : Real.cos β < x ∧ x < Real.cos α := by
    change x ∈ Set.uIoo (Real.cos α) (Real.cos β) at hx
    rw [Set.uIoo_of_ge (le_of_lt hcos)] at hx

    simpa [partitionPoint, α, β] using hx
  have hlo : α < Real.arccos x := by
    have hxlow : -1 ≤ x := le_trans (Real.neg_one_le_cos β) hx'.1.le
    have h := Real.arccos_lt_arccos hxlow hx'.2
      (Real.cos_le_one α)
    rw [Real.arccos_cos hα0 hαπ] at h
    exact h
  have hhi : Real.arccos x < β := by
    have hxhigh : x ≤ 1 := le_trans hx'.2.le (Real.cos_le_one α)
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos β) hx'.1 hxhigh
    rw [Real.arccos_cos hβ0 hβπ] at h
    exact h
  have hmulα : (n:ℝ) * α = (j:ℝ) * Real.pi := by
    dsimp [α, angle]
    have hn' : (n:ℝ) ≠ 0 := ne_of_gt hnR
    field_simp
  have hmulβ : (n:ℝ) * β = ((j+1:ℕ):ℝ) * Real.pi := by
    dsimp [β, angle]
    have hn' : (n:ℝ) ≠ 0 := ne_of_gt hnR
    field_simp
  refine ⟨⟨le_trans (Real.neg_one_le_cos β) hx'.1.le,
      le_trans hx'.2.le (Real.cos_le_one α)⟩,
    lt_of_le_of_lt hα0 hlo, lt_of_lt_of_le hhi hβπ, ?_, ?_⟩
  · rw [← hmulα]

    exact mul_lt_mul_of_pos_left hlo hnR
  · rw [← hmulβ]
    exact mul_lt_mul_of_pos_left hhi hnR


end TwelveSeats.MomentCosineCells
end

-- Source: MomentMeshSign.lean

/-! The second-kind Chebyshev polynomial has alternating sign in each open
cosine mesh cell. This identifies which sparse factor selects that cell. -/
noncomputable section
namespace TwelveSeats.MomentMeshSign
open TwelveSeats.MomentCosineCells

theorem chebyshev_mesh_sign (m j : ℕ) (hm : 2 ≤ m) (hj : j < m) (x : ℝ)
    (hx : x ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1))) :
    0 < (-1:ℝ)^j *
      (Polynomial.Chebyshev.U ℝ (((m-1 : ℕ) : ℤ))).eval x := by
  obtain ⟨hxI, hθ0, hθπ, hleft, hright⟩ := arccos_cell (by omega : 0 < m) hj x hx
  let θ := Real.arccos x
  let t := (m:ℝ)*θ - (j:ℝ)*Real.pi
  have ht0 : 0 < t := by dsimp [t, θ]; linarith
  have htπ : t < Real.pi := by
    dsimp [t, θ]
    have hcast : ((j+1 : ℕ) : ℝ) = (j:ℝ)+1 := by norm_num
    rw [hcast] at hright
    linarith
  have hsint : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin : Real.sin ((m:ℝ)*θ) = (-1:ℝ)^j * Real.sin t := by
    have hangle : (m:ℝ)*θ = t+(j:ℝ)*Real.pi := by dsimp [t]; ring
    rw [hangle, Real.sin_add_nat_mul_pi]
  have hU := Polynomial.Chebyshev.U_real_cos θ (((m-1 : ℕ) : ℤ))
  have hind : (((((m-1 : ℕ) : ℤ)+1) : ℝ)) = (m:ℝ) := by
    have hnat : (m-1)+1 = m := by omega
    exact_mod_cast hnat
  rw [hind, hsin] at hU
  have hsign : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by
    rw [← pow_add]
    norm_num
  have hprod : (((-1:ℝ)^j *
      (Polynomial.Chebyshev.U ℝ (((m-1 : ℕ) : ℤ))).eval (Real.cos θ)) *
      Real.sin θ) = Real.sin t := by
    rw [mul_assoc, hU, ← mul_assoc, hsign]
    ring
  have hpos : 0 < (-1:ℝ)^j *
      (Polynomial.Chebyshev.U ℝ (((m-1 : ℕ) : ℤ))).eval (Real.cos θ) := by
    rw [← hprod] at hsint
    nlinarith
  rw [show Real.cos θ = x by
    dsimp [θ]
    exact Real.cos_arccos hxI.1 hxI.2] at hpos
  exact hpos

end TwelveSeats.MomentMeshSign
end

-- Source: MomentLaurentFactor.lean

/-! Two sparse polynomial factorization identities motivated by the Laurent
substitution x=(z+z⁻¹)/2. No connection to the Chebyshev numerator,
moment integrals, or optimality is asserted in this module. -/
namespace TwelveSeats.MomentLaurentFactor

theorem positive_level_factor {R : Type*} [CommRing R] (m : ℕ) (z κ : R) :
    z^(2*m+2) - κ^2*z^(2*m) - 1 + κ^2*z^2 -
        2*κ*(z^(m+2)-z^m) =
      (z^m*(z+κ)-(1+κ*z)) * (z^m*(z-κ)+(1-κ*z)) := by
  have h : z^(2*m) = (z^m)^2 := by rw [Nat.mul_comm 2 m, pow_mul]
  rw [pow_add, h, pow_add]
  ring

theorem negative_level_factor {R : Type*} [CommRing R] (m : ℕ) (z κ : R) :
    z^(2*m+2) - κ^2*z^(2*m) - 1 + κ^2*z^2 +
        2*κ*(z^(m+2)-z^m) =
      (z^m*(z-κ)-(1-κ*z)) * (z^m*(z+κ)+(1+κ*z)) := by
  have h : z^(2*m) = (z^m)^2 := by rw [Nat.mul_comm 2 m, pow_mul]
  rw [pow_add, h, pow_add]
  ring

end TwelveSeats.MomentLaurentFactor

-- Source: MomentSparseRootCoeffs.lean

/-! The two sparse Laurent-factor polynomials share their high coefficients.
Consequently, under explicitly assumed splitting, their low elementary
symmetric root functions agree. This does not prove the moment integrals. -/
noncomputable section
namespace TwelveSeats.MomentSparseRootCoeffs

open Polynomial

def plusPoly (m : ℕ) (κ : ℂ) : ℂ[X] :=
  X^(m+1) + C κ * X^m + (1 + C κ * X)

def minusPoly (m : ℕ) (κ : ℂ) : ℂ[X] :=
  X^(m+1) + C κ * X^m - (1 + C κ * X)

theorem plus_eval (m : ℕ) (κ z : ℂ) :
    (plusPoly m κ).eval z = z^m*(z+κ)+(1+κ*z) := by
  simp [plusPoly, pow_succ]
  ring

theorem minus_eval (m : ℕ) (κ z : ℂ) :
    (minusPoly m κ).eval z = z^m*(z+κ)-(1+κ*z) := by
  simp [minusPoly, pow_succ]
  ring

theorem positive_level (m : ℕ) (κ z : ℂ) :
    z^(2*m+2) - κ^2*z^(2*m) - 1 + κ^2*z^2 -
        2*κ*(z^(m+2)-z^m) =
      (minusPoly m κ).eval z * (plusPoly m (-κ)).eval z := by
  rw [minus_eval, plus_eval]
  simpa [sub_eq_add_neg] using TwelveSeats.MomentLaurentFactor.positive_level_factor m z κ

theorem negative_level (m : ℕ) (κ z : ℂ) :
    z^(2*m+2) - κ^2*z^(2*m) - 1 + κ^2*z^2 +
        2*κ*(z^(m+2)-z^m) =
      (minusPoly m (-κ)).eval z * (plusPoly m κ).eval z := by
  rw [minus_eval, plus_eval]
  simpa [sub_eq_add_neg] using TwelveSeats.MomentLaurentFactor.negative_level_factor m z κ

theorem high_coeff_equal (m : ℕ) (κ : ℂ) (k : ℕ) (hk : 2 ≤ k) :
    (plusPoly m κ).coeff k = (minusPoly m κ).coeff k := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : 1 ≠ k := by omega
  simp [plusPoly, minusPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one, hk0, hk1]

private theorem lower_degree (m : ℕ) (κ : ℂ) (hm : 2 ≤ m) :
    (C κ * X^m + (1 + C κ * X) : ℂ[X]).natDegree < m+1 := by
  have ha : (C κ * X^m : ℂ[X]).natDegree ≤ m := by
    calc
      _ ≤ (C κ : ℂ[X]).natDegree + (X^m : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ m := by simp
  have hb : (1 + C κ * X : ℂ[X]).natDegree ≤ 1 := by
    have hmul : (C κ * X : ℂ[X]).natDegree ≤ 1 := by
      calc
        _ ≤ (C κ : ℂ[X]).natDegree + (X : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 := by simp
    exact (Polynomial.natDegree_add_le _ _).trans (by simp [hmul])
  exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)

private theorem lower_degree_neg (m : ℕ) (κ : ℂ) (hm : 2 ≤ m) :
    (C κ * X^m - (1 + C κ * X) : ℂ[X]).natDegree < m+1 := by
  have ha : (C κ * X^m : ℂ[X]).natDegree ≤ m := by
    calc
      _ ≤ (C κ : ℂ[X]).natDegree + (X^m : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ m := by simp
  have hb : (1 + C κ * X : ℂ[X]).natDegree ≤ 1 := by
    have hmul : (C κ * X : ℂ[X]).natDegree ≤ 1 := by
      calc
        _ ≤ (C κ : ℂ[X]).natDegree + (X : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 := by simp
    exact (Polynomial.natDegree_add_le _ _).trans (by simp [hmul])
  exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by omega)

theorem plus_monic_degree (m : ℕ) (κ : ℂ) (hm : 2 ≤ m) :
    (plusPoly m κ).IsMonicOfDegree (m+1) := by
  have hbase : (X^(m+1) : ℂ[X]).IsMonicOfDegree (m+1) :=
    ⟨by simp, Polynomial.monic_X_pow _⟩
  simpa [plusPoly, add_assoc] using hbase.add_right (lower_degree m κ hm)

theorem minus_monic_degree (m : ℕ) (κ : ℂ) (hm : 2 ≤ m) :
    (minusPoly m κ).IsMonicOfDegree (m+1) := by
  have hbase : (X^(m+1) : ℂ[X]).IsMonicOfDegree (m+1) :=
    ⟨by simp, Polynomial.monic_X_pow _⟩
  simpa [minusPoly, add_sub_assoc] using hbase.add_right (lower_degree_neg m κ hm)

theorem low_root_esymm_equal (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hplus : (plusPoly m κ).Splits) (hminus : (minusPoly m κ).Splits)
    (k : ℕ) (hk : k ≤ m-1) :
    (plusPoly m κ).roots.esymm k = (minusPoly m κ).roots.esymm k := by
  have hp := plus_monic_degree m κ hm
  have hn := minus_monic_degree m κ hm
  let j := m+1-k
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hjp : j ≤ (plusPoly m κ).natDegree := by rw [hp.natDegree_eq]; dsimp [j]; omega
  have hjn : j ≤ (minusPoly m κ).natDegree := by rw [hn.natDegree_eq]; dsimp [j]; omega
  have hsub : m+1-j = k := by dsimp [j]; omega
  have hcoeff := high_coeff_equal m κ j hj
  have hpc := Polynomial.coeff_eq_esymm_roots_of_splits hplus hjp
  have hnc := Polynomial.coeff_eq_esymm_roots_of_splits hminus hjn
  rw [hp.natDegree_eq, hp.leadingCoeff_eq, hsub] at hpc
  rw [hn.natDegree_eq, hn.leadingCoeff_eq, hsub] at hnc
  have hsign : (-1 : ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hsign
  calc
    _ = (plusPoly m κ).coeff j := by simpa using hpc.symm
    _ = (minusPoly m κ).coeff j := hcoeff
    _ = _ := by simpa using hnc

end TwelveSeats.MomentSparseRootCoeffs
end

-- Source: MomentJoukowskiChebyshev.lean

/-! A Joukowski/Laurent identity for second-kind Chebyshev polynomials.
This is an algebraic bridge, not a continuous-moment proof. -/
noncomputable section
namespace TwelveSeats.MomentJoukowskiChebyshev

def joukowski (z : ℂ) : ℂ := (z+z⁻¹)/2

def uval (m : ℕ) (z : ℂ) : ℂ :=
  (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (joukowski z)

private theorem uval_recurrence (m : ℕ) (z : ℂ) :
    uval (m+2) z = (z+z⁻¹)*uval (m+1) z-uval m z := by
  unfold uval joukowski
  rw [show ((m+2 : ℕ) : ℤ) = (m : ℤ)+2 by omega,
    Polynomial.Chebyshev.U_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  have hcast : ((m+1 : ℕ) : ℤ) = (m : ℤ)+1 := by omega
  rw [hcast]
  ring

/-- The inverse is only used for nonzero `z`. -/
theorem chebyshev_laurent (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    z^m*(z^2-1)*uval m z = z^(2*m+2)-1 := by
  induction m using Nat.twoStepInduction with
  | zero =>
      simp [uval, Polynomial.Chebyshev.U_zero]
  | one =>
      simp only [uval, Nat.cast_one, Polynomial.Chebyshev.U_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, joukowski]
      field_simp
      ring
  | more n ih0 ih1 =>
      rw [uval_recurrence]
      have hid : z*(z+z⁻¹) = z^2+1 := by
        field_simp
      have hpow0 : z^(n+2) = z^n*z^2 := by rw [pow_add]
      have hpow1 : z^(n+1) = z^n*z := by rw [pow_add, pow_one]
      have hpow2 : z^(2*(n+2)+2) = z^(2*n+2)*z^4 := by
        have he : 2*(n+2)+2 = (2*n+2)+4 := by omega
        rw [he, pow_add]
      have hpow3 : z^(2*(n+1)+2) = z^(2*n+2)*z^2 := by
        have he : 2*(n+1)+2 = (2*n+2)+2 := by omega
        rw [he, pow_add]
      rw [hpow0, hpow2]
      rw [hpow1, hpow3] at ih1
      linear_combination (z^2+1)*ih1-z^2*ih0 +
        z^n*(z^2-1)*uval (n+1) z * (z*hid)

/-- Shift the Laurent identity by two Chebyshev orders. -/
theorem chebyshev_laurent_shift (m : ℕ) (z : ℂ) (hz : z ≠ 0) (hm : 2 ≤ m) :
    z^m*(z^2-1)*uval (m-2) z = z^(2*m)-z^2 := by
  have h := chebyshev_laurent (m-2) z hz
  have hpow1 : z^m = z^(m-2)*z^2 := by
    have he : m = (m-2)+2 := by omega
    calc
      z^m = z^((m-2)+2) := congrArg (fun n : ℕ => z^n) he
      _ = _ := pow_add z _ _
  have hpow2 : z^(2*m) = z^(2*(m-2)+2)*z^2 := by
    have he : 2*m = (2*(m-2)+2)+2 := by omega
    calc
      z^(2*m) = z^((2*(m-2)+2)+2) := congrArg (fun n : ℕ => z^n) he
      _ = _ := pow_add z _ _
  rw [hpow1, hpow2]
  linear_combination z^2*h

/-- The two sparse factors encode the positive threshold away from the
extraneous Joukowski endpoints. -/
theorem positive_threshold_factor (m : ℕ) (κ z : ℂ) (hz : z ≠ 0) (hm : 2 ≤ m) :
    z^m*(z^2-1)*(uval m z - κ^2*uval (m-2) z - 2*κ) =
      (TwelveSeats.MomentSparseRootCoeffs.minusPoly m κ).eval z *
      (TwelveSeats.MomentSparseRootCoeffs.plusPoly m (-κ)).eval z := by
  rw [← TwelveSeats.MomentSparseRootCoeffs.positive_level]
  have h0 := chebyshev_laurent m z hz
  have h1 := chebyshev_laurent_shift m z hz hm
  have hpow : z^m*(z^2-1) = z^(m+2)-z^m := by
    rw [pow_add]
    ring
  linear_combination h0-κ^2*h1-2*κ*hpow

theorem negative_threshold_factor (m : ℕ) (κ z : ℂ) (hz : z ≠ 0) (hm : 2 ≤ m) :
    z^m*(z^2-1)*(uval m z - κ^2*uval (m-2) z + 2*κ) =
      (TwelveSeats.MomentSparseRootCoeffs.minusPoly m (-κ)).eval z *
      (TwelveSeats.MomentSparseRootCoeffs.plusPoly m κ).eval z := by
  rw [← TwelveSeats.MomentSparseRootCoeffs.negative_level]
  have h0 := chebyshev_laurent m z hz
  have h1 := chebyshev_laurent_shift m z hz hm
  have hpow : z^m*(z^2-1) = z^(m+2)-z^m := by
    rw [pow_add]
    ring
  linear_combination h0-κ^2*h1+2*κ*hpow

private theorem nonzero_prefactor (m : ℕ) (z : ℂ) (hz : z ≠ 0)
    (hone : z ≠ 1) (hnegone : z ≠ -1) : z^m*(z^2-1) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ hz)
  apply sub_ne_zero.mpr
  intro h
  rcases sq_eq_one_iff.mp h with h | h
  · exact hone h
  · exact hnegone h

theorem minus_root_positive_level (m : ℕ) (κ z : ℂ) (hm : 2 ≤ m)
    (hz : z ≠ 0) (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (TwelveSeats.MomentSparseRootCoeffs.minusPoly m κ).IsRoot z) :
    uval m z - κ^2*uval (m-2) z = 2*κ := by
  have h := positive_threshold_factor m κ z hz hm
  rw [Polynomial.IsRoot.def] at hroot
  rw [hroot, zero_mul] at h
  have hn := nonzero_prefactor m z hz hone hnegone
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)

theorem plus_root_negative_level (m : ℕ) (κ z : ℂ) (hm : 2 ≤ m)
    (hz : z ≠ 0) (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (TwelveSeats.MomentSparseRootCoeffs.plusPoly m κ).IsRoot z) :
    uval m z - κ^2*uval (m-2) z = -2*κ := by
  have h := negative_threshold_factor m κ z hz hm
  rw [Polynomial.IsRoot.def] at hroot
  rw [hroot, mul_zero] at h
  have hn := nonzero_prefactor m z hz hone hnegone
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hn)

end TwelveSeats.MomentJoukowskiChebyshev
end

-- Source: MomentSparseRootCircle.lean

/-! For real 0 ≤ κ < 1, the sparse threshold factors have only unit-circle
roots. This does not yet connect those roots to the continuous moment. -/
noncomputable section
namespace TwelveSeats.MomentSparseRootCircle
open TwelveSeats.MomentSparseRootCoeffs

private theorem norm_identity (κ : ℝ) (z : ℂ) :
    Complex.normSq (z + (κ : ℂ)) - Complex.normSq (1 + (κ : ℂ)*z) =
      (Complex.normSq z - 1) * (1-κ^2) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem circle_of_equal_norm (m : ℕ) (κ : ℝ) (z : ℂ)
    (hκsq : κ^2 < 1)
    (hequal : Complex.normSq (z^m * (z+(κ : ℂ))) =
      Complex.normSq (1+(κ : ℂ)*z)) : Complex.normSq z = 1 := by
  let r := Complex.normSq z
  let a := Complex.normSq (z+(κ : ℂ))
  let b := Complex.normSq (1+(κ : ℂ)*z)
  have hr : 0 ≤ r := Complex.normSq_nonneg z
  have ha : 0 ≤ a := Complex.normSq_nonneg _
  have hid : a-b = (r-1)*(1-κ^2) := norm_identity κ z
  have hab : r^m*a = b := by
    simpa [r, a, b, Complex.normSq_mul, map_pow] using hequal
  have hdelta : 0 < 1-κ^2 := by linarith
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · have hp : r^m ≤ 1 := pow_le_one₀ hr hlt.le
    have hpneg : (r^m-1)*a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ha
    have hdneg : (r-1)*(1-κ^2) < 0 := mul_neg_of_neg_of_pos (by linarith) hdelta
    nlinarith
  · exact heq
  · have hp : 1 ≤ r^m := one_le_pow₀ hgt.le
    have hppos : 0 ≤ (r^m-1)*a := mul_nonneg (by linarith) ha
    have hdpos : 0 < (r-1)*(1-κ^2) := mul_pos (by linarith) hdelta
    nlinarith

theorem plus_root_on_circle (m : ℕ) (κ : ℝ) (z : ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hz : (plusPoly m (κ : ℂ)).IsRoot z) : Complex.normSq z = 1 := by
  have hz' : z^m*(z+(κ:ℂ)) = -(1+(κ:ℂ)*z) := by
    rw [Polynomial.IsRoot.def, plus_eval] at hz
    exact eq_neg_of_add_eq_zero_left hz
  apply circle_of_equal_norm m κ z (by nlinarith)
  rw [hz', Complex.normSq_neg]

theorem minus_root_on_circle (m : ℕ) (κ : ℝ) (z : ℂ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hz : (minusPoly m (κ : ℂ)).IsRoot z) : Complex.normSq z = 1 := by
  have hz' : z^m*(z+(κ:ℂ)) = 1+(κ:ℂ)*z := by
    rw [Polynomial.IsRoot.def, minus_eval] at hz
    exact sub_eq_zero.mp hz
  apply circle_of_equal_norm m κ z (by nlinarith)
  rw [hz']

theorem plus_root_on_circle_sq (m : ℕ) (κ : ℝ) (z : ℂ)
    (hκ : κ^2 < 1)
    (hz : (plusPoly m (κ : ℂ)).IsRoot z) : Complex.normSq z = 1 := by
  have hz' : z^m*(z+(κ:ℂ)) = -(1+(κ:ℂ)*z) := by
    rw [Polynomial.IsRoot.def, plus_eval] at hz
    exact eq_neg_of_add_eq_zero_left hz
  apply circle_of_equal_norm m κ z hκ
  rw [hz', Complex.normSq_neg]

theorem minus_root_on_circle_sq (m : ℕ) (κ : ℝ) (z : ℂ)
    (hκ : κ^2 < 1)
    (hz : (minusPoly m (κ : ℂ)).IsRoot z) : Complex.normSq z = 1 := by
  have hz' : z^m*(z+(κ:ℂ)) = 1+(κ:ℂ)*z := by
    rw [Polynomial.IsRoot.def, minus_eval] at hz
    exact sub_eq_zero.mp hz
  apply circle_of_equal_norm m κ z hκ
  rw [hz']

end TwelveSeats.MomentSparseRootCircle
end

-- Source: MomentJoukowskiRealRoots.lean

/-! Non-endpoint roots of the two sparse factors project to real Chebyshev
threshold crossings. This does not yet sum crossings into integrals. -/
noncomputable section
namespace TwelveSeats.MomentJoukowskiRealRoots
open TwelveSeats.MomentJoukowskiChebyshev TwelveSeats.MomentSparseRootCoeffs
  TwelveSeats.MomentSparseRootCircle

private theorem circle_ne_zero (z : ℂ) (h : Complex.normSq z = 1) : z ≠ 0 := by
  intro hz
  subst z
  norm_num at h

theorem joukowski_eq_real_part (z : ℂ) (h : Complex.normSq z = 1) :
    joukowski z = (z.re : ℂ) := by
  have hmul : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, h]
    norm_num
  have hinv : z⁻¹ = (starRingEnd ℂ) z := inv_eq_of_mul_eq_one_right hmul
  rw [joukowski, hinv, Complex.add_conj]
  push_cast
  ring

theorem uval_eq_real_part (m : ℕ) (z : ℂ) (h : Complex.normSq z = 1) :
    uval m z = (((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval z.re : ℝ) : ℂ) := by
  unfold uval
  rw [joukowski_eq_real_part z h,
    ← Polynomial.Chebyshev.map_U Complex.ofRealHom, Polynomial.eval_map]
  change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re) _ =
    Complex.ofRealHom _
  exact Polynomial.eval₂_at_apply Complex.ofRealHom z.re

/-- A Chebyshev value is the imaginary-part quotient of a unit-circle power;
the equation is valid even at the two real endpoints. -/
theorem unit_imag_pow (n : ℕ) (z : ℂ) (hc : Complex.normSq z = 1) :
    z.im * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval z.re =
      (z^(n+1)).im := by
  have hz := circle_ne_zero z hc
  have hmul : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, hc]
    norm_num
  have hinv : z⁻¹ = (starRingEnd ℂ) z := inv_eq_of_mul_eq_one_right hmul
  have hfac : z^(n+1)*(z-z⁻¹) = z^n*(z^2-1) := by
    rw [pow_succ]
    field_simp
  have hinvpow : z^(n+1)*(z⁻¹)^(n+1) = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz)]
  have hpow : z^(n+1)*z^(n+1) = z^(2*n+2) := by
    rw [← pow_add]
    congr 1
    omega
  have hcomplex : (z-z⁻¹)*uval n z = z^(n+1)-(z⁻¹)^(n+1) := by
    apply mul_left_cancel₀ (pow_ne_zero _ hz)
    calc
      z^(n+1)*((z-z⁻¹)*uval n z) = z^n*(z^2-1)*uval n z := by
        rw [← mul_assoc, hfac]
      _ = z^(2*n+2)-1 := chebyshev_laurent n z hz
      _ = z^(n+1)*(z^(n+1)-(z⁻¹)^(n+1)) := by rw [mul_sub, hpow, hinvpow]
  rw [hinv, ← map_pow, uval_eq_real_part n z hc] at hcomplex
  have him := congrArg Complex.im hcomplex
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero] at him
  nlinarith

private theorem circle_im_ne_zero (z : ℂ) (hc : Complex.normSq z = 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1) : z.im ≠ 0 := by
  intro him
  have hre : z.re^2 = 1 := by
    simp only [Complex.normSq_apply] at hc
    nlinarith
  rcases sq_eq_one_iff.mp hre with h | h
  · apply hone
    apply Complex.ext
    · simpa using h
    · simpa using him
  · apply hnegone
    apply Complex.ext
    · simpa using h
    · simpa using him

private theorem factor_root_U_identity (m : ℕ) (κ s : ℝ) (z : ℂ)
    (hm : 1 ≤ m) (hc : Complex.normSq z = 1) (him : z.im ≠ 0)
    (heq : z^m*(z+(κ:ℂ)) = (s:ℂ)*(1+(κ:ℂ)*z)) :
    (Polynomial.Chebyshev.U ℝ ((m-1 : ℕ) : ℤ)).eval z.re *
      Complex.normSq (z+(κ:ℂ)) = s*(κ^2-1) := by
  let U := (Polynomial.Chebyshev.U ℝ ((m-1 : ℕ) : ℤ)).eval z.re
  have hind : (m-1)+1 = m := by omega
  have himpow : (z^m).im = z.im*U := by
    have h := unit_imag_pow (m-1) z hc
    rw [hind] at h
    exact h.symm
  have hr := congrArg Complex.re heq
  have hi := congrArg Complex.im heq
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    zero_mul, zero_add, add_zero, sub_zero] at hr hi
  rw [himpow] at hr hi
  have hzero : z.im *
      (U * Complex.normSq (z+(κ:ℂ)) - s*(κ^2-1)) = 0 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    linear_combination (z.re+κ)*hi-z.im*hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left him)

theorem plus_root_U_positive (m : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (plusPoly m (κ:ℂ)).IsRoot z) :
    0 < (Polynomial.Chebyshev.U ℝ ((m-1 : ℕ) : ℤ)).eval z.re := by
  have hc := plus_root_on_circle_sq m κ z hκ hroot
  have him := circle_im_ne_zero z hc hone hnegone
  have heq : z^m*(z+(κ:ℂ)) = ((-1:ℝ):ℂ)*(1+(κ:ℂ)*z) := by
    rw [Polynomial.IsRoot.def, plus_eval] at hroot
    have h := eq_neg_of_add_eq_zero_left hroot
    simpa using h
  have hi := factor_root_U_identity m κ (-1) z (by omega) hc him heq
  have ha := Complex.normSq_nonneg (z+(κ:ℂ))
  nlinarith

theorem minus_root_U_negative (m : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (minusPoly m (κ:ℂ)).IsRoot z) :
    (Polynomial.Chebyshev.U ℝ ((m-1 : ℕ) : ℤ)).eval z.re < 0 := by
  have hc := minus_root_on_circle_sq m κ z hκ hroot
  have him := circle_im_ne_zero z hc hone hnegone
  have heq : z^m*(z+(κ:ℂ)) = ((1:ℝ):ℂ)*(1+(κ:ℂ)*z) := by
    rw [Polynomial.IsRoot.def, minus_eval] at hroot
    have h := sub_eq_zero.mp hroot
    simpa using h
  have hi := factor_root_U_identity m κ 1 z (by omega) hc him heq
  have ha := Complex.normSq_nonneg (z+(κ:ℂ))
  nlinarith

def realNumerator (m : ℕ) (κ x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
    κ^2*(Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x

theorem minus_root_projects_to_positive_level (m : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (minusPoly m (κ : ℂ)).IsRoot z) :
    realNumerator m κ z.re = 2*κ := by
  have hc := minus_root_on_circle_sq m κ z hκ hroot
  have hz := circle_ne_zero z hc
  have hh := minus_root_positive_level m (κ : ℂ) z hm hz hone hnegone hroot
  rw [uval_eq_real_part m z hc, uval_eq_real_part (m-2) z hc] at hh
  have hidx : (((m-2 : ℕ) : ℤ)) = (m : ℤ)-2 := by omega
  rw [hidx] at hh
  have hcast : ((realNumerator m κ z.re : ℝ) : ℂ) = ((2*κ : ℝ) : ℂ) := by
    unfold realNumerator
    push_cast
    push_cast at hh
    exact hh
  exact Complex.ofReal_injective hcast

theorem plus_root_projects_to_negative_level (m : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (plusPoly m (κ : ℂ)).IsRoot z) :
    realNumerator m κ z.re = -2*κ := by
  have hc := plus_root_on_circle_sq m κ z hκ hroot
  have hz := circle_ne_zero z hc
  have hh := plus_root_negative_level m (κ : ℂ) z hm hz hone hnegone hroot
  rw [uval_eq_real_part m z hc, uval_eq_real_part (m-2) z hc] at hh
  have hidx : (((m-2 : ℕ) : ℤ)) = (m : ℤ)-2 := by omega
  rw [hidx] at hh
  have hcast : ((realNumerator m κ z.re : ℝ) : ℂ) = ((-2*κ : ℝ) : ℂ) := by
    unfold realNumerator
    push_cast
    push_cast at hh
    exact hh
  exact Complex.ofReal_injective hcast

end TwelveSeats.MomentJoukowskiRealRoots
end

-- Source: MomentRootMesh.lean

/-! Sparse factor roots project to the positive or negative threshold on mesh
cells of the matching parity. No assertion about the complete root inventory
or the continuous-moment integral is made here. -/
noncomputable section
namespace TwelveSeats.MomentRootMesh
open TwelveSeats.MomentMeshSign TwelveSeats.MomentCosineCells
  TwelveSeats.MomentJoukowskiRealRoots TwelveSeats.MomentSparseRootCoeffs

theorem plus_root_has_even_cell (m j : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hj : j < m) (hκ : κ^2 < 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (plusPoly m (κ:ℂ)).IsRoot z)
    (hcell : z.re ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1))) :
    (-1:ℝ)^j = 1 := by
  have hs := chebyshev_mesh_sign m j hm hj z.re hcell
  have hp := plus_root_U_positive m κ z hm hκ hone hnegone hroot
  rcases neg_one_pow_eq_or ℝ j with h | h
  · exact h
  · rw [h] at hs
    linarith

theorem minus_root_has_odd_cell (m j : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hj : j < m) (hκ : κ^2 < 1)
    (hone : z ≠ 1) (hnegone : z ≠ -1)
    (hroot : (minusPoly m (κ:ℂ)).IsRoot z)
    (hcell : z.re ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1))) :
    (-1:ℝ)^j = -1 := by
  have hs := chebyshev_mesh_sign m j hm hj z.re hcell
  have hn := minus_root_U_negative m κ z hm hκ hone hnegone hroot
  rcases neg_one_pow_eq_or ℝ j with h | h
  · rw [h] at hs
    linarith
  · exact h

end TwelveSeats.MomentRootMesh
end

-- Source: MomentChosenRootExistence.lean

/-! Construct a selected sparse-factor root above each supplied strict
threshold crossing. Existence of the crossings and global root counting are
separate obligations. -/
noncomputable section
namespace TwelveSeats.MomentChosenRootExistence
open TwelveSeats.MomentCosineCells TwelveSeats.MomentMeshSign
  TwelveSeats.MomentJoukowskiChebyshev TwelveSeats.MomentJoukowskiRealRoots
  TwelveSeats.MomentSparseRootCoeffs

def upperCircle (x : ℝ) : ℂ := ⟨x, Real.sqrt (1-x^2)⟩

private theorem cell_interior (m j : ℕ) (hm : 0 < m) (hj : j < m) (x : ℝ)
    (hx : x ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1))) :
    -1 < x ∧ x < 1 := by
  obtain ⟨hxI, hzero, hpi, _, _⟩ := arccos_cell hm hj x hx
  have hx1 : x ≠ 1 := by
    intro h
    subst x
    simp at hzero
  have hxn : x ≠ -1 := by
    intro h
    subst x
    simp at hpi
  exact ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxn), lt_of_le_of_ne hxI.2 hx1⟩

private theorem upper_properties (x : ℝ) (hx : -1 < x ∧ x < 1) :
    (upperCircle x).re = x ∧ 0 < (upperCircle x).im ∧
      Complex.normSq (upperCircle x) = 1 := by
  have hrad : 0 < 1-x^2 := by nlinarith
  have hsqrt : (Real.sqrt (1-x^2))^2 = 1-x^2 := Real.sq_sqrt hrad.le
  constructor
  · rfl
  constructor
  · exact Real.sqrt_pos.mpr hrad
  · simp only [upperCircle, Complex.normSq_apply]
    nlinarith

private theorem upper_nonzero_endpoints (z : ℂ) (him : 0 < z.im) :
    z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
  constructor
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  constructor
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith

private theorem lift_real_level (m : ℕ) (κ x level : ℝ) (hm : 2 ≤ m)
    (hlevel : realNumerator m κ x = level) :
    let z := upperCircle x
    Complex.normSq z = 1 →
    uval m z - (κ:ℂ)^2*uval (m-2) z = (level:ℂ) := by
  intro z hc
  rw [uval_eq_real_part m z hc, uval_eq_real_part (m-2) z hc]
  have hidx : (((m-2:ℕ):ℤ)) = (m:ℤ)-2 := by omega
  rw [hidx]
  change (((Polynomial.Chebyshev.U ℝ (m:ℤ)).eval x : ℝ):ℂ) -
      (κ:ℂ)^2*(((Polynomial.Chebyshev.U ℝ ((m:ℤ)-2)).eval x : ℝ):ℂ) = _
  have h := congrArg Complex.ofRealHom hlevel
  simp only [realNumerator, map_sub, map_mul, map_pow] at h
  exact h

theorem negative_level_even_has_plus_upper_root (m j : ℕ) (κ x : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ : κ^2 < 1)
    (hx : x ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1)))
    (heven : (-1:ℝ)^j = 1) (hlevel : realNumerator m κ x = -2*κ) :
    ∃ z : ℂ, z.re = x ∧ 0 < z.im ∧ (plusPoly m (κ:ℂ)).IsRoot z := by
  let z := upperCircle x
  obtain ⟨hre, him, hc⟩ := upper_properties x (cell_interior m j (by omega) hj x hx)
  obtain ⟨hz, hone, hneg⟩ := upper_nonzero_endpoints z him
  have hval := lift_real_level m κ x (-2*κ) hm hlevel hc
  have hf := negative_threshold_factor m (κ:ℂ) z hz hm
  have hinner : uval m z - (κ:ℂ)^2*uval (m-2) z + 2*(κ:ℂ) = 0 := by
    rw [hval]
    push_cast
    ring
  rw [hinner, mul_zero] at hf
  have hsign := chebyshev_mesh_sign m j hm hj x hx
  rw [heven] at hsign
  simp only [one_mul] at hsign
  rcases mul_eq_zero.mp hf.symm with hminus | hplus
  · have hroot : (minusPoly m ((-κ:ℝ):ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot.def]
      simpa using hminus
    have hnegU := minus_root_U_negative m (-κ) z hm (by simpa using hκ) hone hneg hroot
    change (Polynomial.Chebyshev.U ℝ (((m-1:ℕ):ℤ))).eval x < 0 at hnegU
    linarith
  · refine ⟨z, hre, him, ?_⟩
    exact hplus

theorem positive_level_odd_has_minus_upper_root (m j : ℕ) (κ x : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ : κ^2 < 1)
    (hx : x ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1)))
    (hodd : (-1:ℝ)^j = -1) (hlevel : realNumerator m κ x = 2*κ) :
    ∃ z : ℂ, z.re = x ∧ 0 < z.im ∧ (minusPoly m (κ:ℂ)).IsRoot z := by
  let z := upperCircle x
  obtain ⟨hre, him, hc⟩ := upper_properties x (cell_interior m j (by omega) hj x hx)
  obtain ⟨hz, hone, hneg⟩ := upper_nonzero_endpoints z him
  have hval := lift_real_level m κ x (2*κ) hm hlevel hc
  have hf := positive_threshold_factor m (κ:ℂ) z hz hm
  have hinner : uval m z - (κ:ℂ)^2*uval (m-2) z - 2*(κ:ℂ) = 0 := by
    rw [hval]
    push_cast
    ring
  rw [hinner, mul_zero] at hf
  have hsign := chebyshev_mesh_sign m j hm hj x hx
  rw [hodd] at hsign
  rcases mul_eq_zero.mp hf.symm with hminus | hplus
  · refine ⟨z, hre, him, ?_⟩
    exact hminus
  · have hroot : (plusPoly m ((-κ:ℝ):ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot.def]
      simpa using hplus
    have hposU := plus_root_U_positive m (-κ) z hm (by simpa using hκ) hone hneg hroot
    change 0 < (Polynomial.Chebyshev.U ℝ (((m-1:ℕ):ℤ))).eval x at hposU
    linarith

end TwelveSeats.MomentChosenRootExistence
end

-- Source: MomentGeneralDual.lean

/-! A conditional dual certificate for every moment order. This proves
optimality when the displayed threshold density is itself feasible; it does
not establish the feasibility or value of any proposed Chebyshev density. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentGeneralDual
open MeasureTheory

def moment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x^k * f x

def mass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, |f x|

def Feasible (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f = T ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def FeasibleBudget (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f ≤ T ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def residual (m : ℕ) (a : Fin m → ℝ) (x : ℝ) : ℝ :=
  x^m - ∑ i : Fin m, a i * x^(i : ℕ)

def threshold (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) (x : ℝ) : ℝ :=
  if γ < residual m a x then 1 else if residual m a x < -γ then -1 else 0

def lag (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  residual m a x * f x - γ * |f x|

theorem threshold_bound (m : ℕ) (a : Fin m → ℝ) (γ x : ℝ) :
    |threshold m a γ x| ≤ 1 := by
  unfold threshold
  split_ifs <;> norm_num

theorem threshold_measurable (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) :
    Measurable (threshold m a γ) := by
  have hr : Continuous (residual m a) := by
    unfold residual
    fun_prop
  unfold threshold
  exact Measurable.ite (measurableSet_lt measurable_const hr.measurable) measurable_const
    (Measurable.ite (measurableSet_lt hr.measurable measurable_const)
      measurable_const measurable_const)

theorem threshold_integrable (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) :
    IntervalIntegrable (threshold m a γ) volume (-1) 1 := by
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound ?_ (threshold_measurable m a γ).aestronglyMeasurable.restrict 1
  · exact Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using threshold_bound m a γ x)
  · simp

theorem threshold_feasible_of_mass_moments (m : ℕ) (a : Fin m → ℝ) (γ T : ℝ)
    (hmass : mass (threshold m a γ) = T)
    (hmoments : ∀ k < m, moment (threshold m a γ) k = 0) :
    Feasible m T (threshold m a γ) :=
  ⟨fun x _ => threshold_bound m a γ x, hmass, hmoments, threshold_integrable m a γ⟩

private theorem scalar {p γ y : ℝ} (hγ : 0 ≤ γ) (hy : |y| ≤ 1) :
    (p ≤ -γ → p*y-γ*|y| ≤ p*(-1)-γ*|(-1:ℝ)|) ∧
    (γ ≤ p → p*y-γ*|y| ≤ p*1-γ*|(1:ℝ)|) ∧
    (-γ ≤ p → p ≤ γ → p*y-γ*|y| ≤ p*0-γ*|(0:ℝ)|) := by
  have yl := (abs_le.mp hy).1
  have yr := (abs_le.mp hy).2
  refine ⟨fun h => ?_, fun h => ?_, fun l h => ?_⟩
  · rw [abs_neg, abs_one]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -γ-p) (by linarith : 0 ≤ y+1),
      mul_le_mul_of_nonneg_left (neg_le_abs y) hγ]
  · rw [abs_one]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-γ) (by linarith : 0 ≤ 1-y),
      mul_le_mul_of_nonneg_left (le_abs_self y) hγ]
  · simp only [abs_zero, mul_zero, sub_self]
    rcases le_total 0 y with u | u
    · rw [abs_of_nonneg u]; nlinarith
    · rw [abs_of_nonpos u]; nlinarith

theorem threshold_pointwise (m : ℕ) (a : Fin m → ℝ) (γ x y : ℝ)
    (hγ : 0 ≤ γ) (hy : |y| ≤ 1) :
    residual m a x*y - γ*|y| ≤ lag m a γ (threshold m a γ) x := by
  obtain ⟨hn, hp, hz⟩ := scalar (p := residual m a x) hγ hy
  unfold lag threshold
  split_ifs with hpos hneg
  · exact hp (le_of_lt hpos)
  · exact hn (le_of_lt hneg)
  · exact hz (by linarith) (by linarith)

private theorem power_integrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun x => x^k*f x) volume (-1) 1 :=
  hf.continuousOn_mul (by fun_prop)

private theorem lower_integrable {m : ℕ} (a : Fin m → ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (fun x => ∑ i : Fin m, a i * (x^(i : ℕ)*f x)) volume (-1) 1 := by
  have hfun :
      (∑ i : Fin m, fun x => a i * (x^(i : ℕ)*f x)) =
        (fun x => ∑ i : Fin m, a i * (x^(i : ℕ)*f x)) := by
    funext x
    simp only [Finset.sum_apply]
  have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
    (fun i _ => (power_integrable hf (i : ℕ)).const_mul (a i))
  rw [hfun] at h
  exact h

theorem lag_integrable {m : ℕ} (a : Fin m → ℝ) (γ : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (lag m a γ f) volume (-1) 1 := by
  have e : lag m a γ f = fun x =>
      x^m*f x - (∑ i : Fin m, a i * (x^(i : ℕ)*f x)) - γ*|f x| := by
    funext x
    simp only [lag, residual, sub_mul, Finset.sum_mul, mul_assoc]
  rw [e]
  exact ((power_integrable hf m).sub (lower_integrable a hf)).sub (hf.abs.const_mul γ)

theorem lag_integral {m : ℕ} (a : Fin m → ℝ) (γ : ℝ) {T : ℝ}
    {f : ℝ → ℝ} (hf : Feasible m T f) :
    (∫ x in (-1 : ℝ)..1, lag m a γ f x) = moment f m - γ*T := by
  obtain ⟨_, hmass, hzero, hint⟩ := hf
  have e : lag m a γ f = fun x =>
      x^m*f x - (∑ i : Fin m, a i * (x^(i : ℕ)*f x)) - γ*|f x| := by
    funext x
    simp only [lag, residual, sub_mul, Finset.sum_mul, mul_assoc]
  have hsum : (∫ x in (-1 : ℝ)..1, ∑ i : Fin m, a i * (x^(i : ℕ)*f x)) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [show (∫ x in (-1 : ℝ)..1, x^(i : ℕ)*f x) = 0 from hzero i i.isLt, mul_zero]
    · intro i _
      exact (power_integrable hint i).const_mul (a i)
  rw [e, intervalIntegral.integral_sub ((power_integrable hint m).sub (lower_integrable a hint))
      (hint.abs.const_mul γ),
      intervalIntegral.integral_sub (power_integrable hint m) (lower_integrable a hint),
      hsum, sub_zero, intervalIntegral.integral_const_mul]
  change moment f m - γ * mass f = _
  rw [hmass]

private theorem compare {m : ℕ} (a : Fin m → ℝ) {γ T : ℝ}
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    {f : ℝ → ℝ} (hf : Feasible m T f) :
    moment f m ≤ moment (threshold m a γ) m := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (lag_integrable a γ hf.2.2.2) (lag_integrable a γ hz.2.2.2)
    (fun x hx => threshold_pointwise m a γ x (f x) hγ
      (hf.1 x ⟨hx.1.le, hx.2.le⟩))
  rw [lag_integral a γ hf, lag_integral a γ hz] at h
  linarith

private theorem moment_neg (f : ℝ → ℝ) (k : ℕ) :
    moment (fun x => -f x) k = -moment f k := by
  simp only [moment, mul_neg, intervalIntegral.integral_neg]

private theorem feasible_neg {m : ℕ} {T : ℝ} {f : ℝ → ℝ}
    (hf : Feasible m T f) : Feasible m T (fun x => -f x) := by
  refine ⟨fun x hx => by simpa using hf.1 x hx, ?_, fun k hk => ?_, hf.2.2.2.neg⟩
  · simpa [mass] using hf.2.1
  · rw [moment_neg, hf.2.2.1 k hk, neg_zero]

/-- A feasible signed-threshold density attains the absolute-moment optimum.
The hypotheses explicitly require all lower moments and the mass constraint;
they do not assume optimality. -/
theorem feasible_threshold_is_optimal (m : ℕ) (a : Fin m → ℝ) (γ T : ℝ)
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    (f : ℝ → ℝ) (hf : Feasible m T f) :
    |moment f m| ≤ moment (threshold m a γ) m := by
  have hpos := compare a hγ hz hf
  have hneg := compare a hγ hz (feasible_neg hf)
  rw [moment_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

private theorem compare_budget {m : ℕ} (a : Fin m → ℝ) {γ T : ℝ}
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    {f : ℝ → ℝ} (hf : FeasibleBudget m T f) :
    moment f m ≤ moment (threshold m a γ) m := by
  have hactual : Feasible m (mass f) f := ⟨hf.1, rfl, hf.2.2⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (lag_integrable a γ hf.2.2.2) (lag_integrable a γ hz.2.2.2)
    (fun x hx => threshold_pointwise m a γ x (f x) hγ
      (hf.1 x ⟨hx.1.le, hx.2.le⟩))
  rw [lag_integral a γ hactual, lag_integral a γ hz] at h
  have hmass := mul_le_mul_of_nonneg_left hf.2.1 hγ
  linarith

private theorem feasibleBudget_neg {m : ℕ} {T : ℝ} {f : ℝ → ℝ}
    (hf : FeasibleBudget m T f) : FeasibleBudget m T (fun x => -f x) := by
  refine ⟨fun x hx => by simpa using hf.1 x hx, ?_, fun k hk => ?_, hf.2.2.2.neg⟩
  · simpa [mass] using hf.2.1
  · rw [moment_neg, hf.2.2.1 k hk, neg_zero]

/-- A feasible threshold using all the budget is optimal even against
competitors allowed to use less than the available mass. -/
theorem feasible_threshold_budget_is_optimal (m : ℕ) (a : Fin m → ℝ) (γ T : ℝ)
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (threshold m a γ) m := by
  have hpos := compare_budget a hγ hz hf
  have hneg := compare_budget a hγ hz (feasibleBudget_neg hf)
  rw [moment_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

end TwelveSeats.MomentGeneralDual

-- Source: MomentBandSupport.lean

/-! Threshold nesting for the cubic continuous moment optimizer's four-band
construction. This does not yet establish higher-order Chebyshev results. -/

noncomputable section
namespace TwelveSeats.MomentBandSupport

def BandSet (b c w : ℝ) : Set ℝ :=
  {x | (w < x ∧ x ≤ 1) ∨ (-c < x ∧ x ≤ -b) ∨
       (-1 < x ∧ x ≤ -w) ∨ (b < x ∧ x ≤ c)}

def box (u v : ℝ) := (Set.Ioc u v).indicator (fun _ => (1 : ℝ))
def band (b c w : ℝ) := fun x =>
  box w 1 x + box (-c) (-b) x - box (-1) (-w) x - box b c x

theorem band_support (b c w : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hcw : c ≤ w) (hw : w ≤ 1) :
    {x | band b c w x ≠ 0} = BandSet b c w := by
  ext x
  simp only [Set.mem_setOf_eq]
  unfold band box BandSet
  simp only [Set.mem_setOf_eq, Set.indicator, Set.mem_Ioc]
  split_ifs <;> norm_num at * <;> simp_all <;> linarith

/-- Convexity of the squared threshold expression rules out loss of support.
No root enumeration or differentiability assumption is needed. -/
theorem threshold_monotone (a b k₁ k₂ : ℝ) (hab : |a-b| ≤ 2)
    (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hk₁ : k₁ ≤ 1)
    (active : 2*k₁ < |a-k₁^2*b|) :
    2*k₂ < |a-k₂^2*b| := by
  have hk₁0 : 0 ≤ k₁ := le_trans hk₂ hk
  have hk₁lt : k₁ < 1 := by
    by_contra hn
    have e : k₁ = 1 := by linarith
    subst k₁
    norm_num at active
    linarith
  have hbound : (a-b)^2 - 4 ≤ 0 := by
    have hmul : 0 ≤ (2-|a-b|)*(2+|a-b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-b); linarith)
    have heq : |a-b|^2 = (a-b)^2 := sq_abs (a-b)
    nlinarith
  have hq₁ : 0 < (a-k₁^2*b)^2 - 4*k₁^2 := by
    have hmul : 0 < (|a-k₁^2*b|-2*k₁)*(|a-k₁^2*b|+2*k₁) :=
      mul_pos (by linarith) (by have := abs_nonneg (a-k₁^2*b); linarith)
    have heq : |a-k₁^2*b|^2 = (a-k₁^2*b)^2 := sq_abs (a-k₁^2*b)
    nlinarith
  by_contra hn
  have hq₂ : (a-k₂^2*b)^2 - 4*k₂^2 ≤ 0 := by
    have hmul : 0 ≤ (2*k₂-|a-k₂^2*b|)*(2*k₂+|a-k₂^2*b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-k₂^2*b); linarith)
    have heq : |a-k₂^2*b|^2 = (a-k₂^2*b)^2 := sq_abs (a-k₂^2*b)
    nlinarith
  have hdiff : 0 ≤ k₁^2-k₂^2 := by nlinarith [sq_nonneg (k₁-k₂)]
  have hone₁ : 0 ≤ 1-k₁^2 := by nlinarith [sq_nonneg (1-k₁)]
  have hone₂ : 0 < 1-k₂^2 := by nlinarith [sq_nonneg (1-k₂)]
  have hleft : 0 < (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) := mul_pos hone₂ hq₁
  have hfirst : (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hone₁ hq₂
  have hsecond : (k₁^2-k₂^2)*((a-b)^2-4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdiff hbound
  have hthird : 0 ≤ b^2*(1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg b) (le_of_lt hone₂)) hdiff) hone₁
  have ident :
      (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) =
      (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) +
      (k₁^2-k₂^2)*((a-b)^2-4) -
      b^2*(1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) := by ring
  linarith

/-- The reported Chebyshev threshold sets nest for every integer order,
including every positive moment order. -/
theorem chebyshev_support_nesting (m : ℤ) (x k₁ k₂ : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hk₁ : k₁ ≤ 1)
    (active : 2*k₁ <
      |(Polynomial.Chebyshev.U ℝ m).eval x -
        k₁^2*(Polynomial.Chebyshev.U ℝ (m-2)).eval x|) :
    2*k₂ < |(Polynomial.Chebyshev.U ℝ m).eval x -
      k₂^2*(Polynomial.Chebyshev.U ℝ (m-2)).eval x| := by
  have hpoly : 2 * Polynomial.Chebyshev.T ℝ m =
      Polynomial.Chebyshev.U ℝ m - Polynomial.Chebyshev.U ℝ (m-2) := by
    simpa using Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (m-2)
  have heval : 2*(Polynomial.Chebyshev.T ℝ m).eval x =
      (Polynomial.Chebyshev.U ℝ m).eval x -
        (Polynomial.Chebyshev.U ℝ (m-2)).eval x := by
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) hpoly
    simpa using h
  have hT : |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
    have h := abs_le.mp hx
    rw [← Real.cos_arccos h.1 h.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  apply threshold_monotone _ _ k₁ k₂ ?_ hk₂ hk hk₁ active
  rw [← heval, abs_mul]
  norm_num
  linarith

theorem parameter_monotone (b₁ b₂ w₁ w₂ : ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hbb : b₂ ≤ b₁)
    (hw₁ : 2*b₁ ≤ w₁) (hw₂ : 2*b₂ ≤ w₂)
    (he₁ : 2*w₁*(w₁-b₁) = 1) (he₂ : 2*w₂*(w₂-b₂) = 1) :
    w₂ ≤ w₁ ∧ w₁-b₁ ≤ w₂-b₂ := by
  have hw₁p : 0 < w₁ := by nlinarith
  have hw₂p : 0 < w₂ := by nlinarith
  have hc₁ : 0 ≤ w₁-b₁ := by linarith
  have hw : w₂ ≤ w₁ := by
    by_contra hn
    have hpos : 0 < (w₂-w₁)*(w₁+w₂-b₁) :=
      mul_pos (by linarith) (by linarith)
    have hnonneg : 0 ≤ (b₁-b₂)*w₂ :=
      mul_nonneg (by linarith) (le_of_lt hw₂p)
    nlinarith
  refine ⟨hw, ?_⟩
  by_contra hn
  have hpos : 0 < w₂*((w₁-b₁)-(w₂-b₂)) :=
    mul_pos hw₂p (by linarith)
  have hnonneg : 0 ≤ (w₁-w₂)*(w₁-b₁) :=
    mul_nonneg (by linarith) hc₁
  nlinarith

theorem bandSet_mono (b₁ b₂ c₁ c₂ w₁ w₂ : ℝ)
    (hb : b₂ ≤ b₁) (hc : c₁ ≤ c₂) (hw : w₂ ≤ w₁) :
    BandSet b₁ c₁ w₁ ⊆ BandSet b₂ c₂ w₂ := by
  intro x hx
  rcases hx with hx | hx | hx | hx
  · exact Or.inl ⟨by linarith [hx.1], hx.2⟩
  · exact Or.inr (Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx.1, by linarith [hx.2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩))

theorem optimal_bandSet_mono (t₁ t₂ w₁ w₂ : ℝ)
    (ht₂ : t₂ ≤ 2) (ht : t₁ ≤ t₂)
    (hw₁ : 2*((1-t₁/2)/2) ≤ w₁)
    (hw₂ : 2*((1-t₂/2)/2) ≤ w₂)
    (he₁ : 2*w₁*(w₁-(1-t₁/2)/2) = 1)
    (he₂ : 2*w₂*(w₂-(1-t₂/2)/2) = 1) :
    BandSet ((1-t₁/2)/2) (w₁-(1-t₁/2)/2) w₁ ⊆
      BandSet ((1-t₂/2)/2) (w₂-(1-t₂/2)/2) w₂ := by
  have hp := parameter_monotone ((1-t₁/2)/2) ((1-t₂/2)/2) w₁ w₂
    (by linarith) (by linarith) (by linarith) hw₁ hw₂ he₁ he₂
  exact bandSet_mono _ _ _ _ _ _ (by linarith) hp.2 hp.1

theorem optimal_band_support_mono (t₁ t₂ w₁ w₂ : ℝ)
    (ht₂ : t₂ ≤ 2) (ht : t₁ ≤ t₂)
    (hw₁ : 2*((1-t₁/2)/2) ≤ w₁) (hupper₁ : w₁ ≤ 1)
    (hw₂ : 2*((1-t₂/2)/2) ≤ w₂) (hupper₂ : w₂ ≤ 1)
    (he₁ : 2*w₁*(w₁-(1-t₁/2)/2) = 1)
    (he₂ : 2*w₂*(w₂-(1-t₂/2)/2) = 1) :
    {x | band ((1-t₁/2)/2) (w₁-(1-t₁/2)/2) w₁ x ≠ 0} ⊆
      {x | band ((1-t₂/2)/2) (w₂-(1-t₂/2)/2) w₂ x ≠ 0} := by
  have hb₁ : 0 ≤ (1-t₁/2)/2 := by linarith
  have hb₂ : 0 ≤ (1-t₂/2)/2 := by linarith
  rw [band_support _ _ _ hb₁ (by linarith) (by linarith) hupper₁,
      band_support _ _ _ hb₂ (by linarith) (by linarith) hupper₂]
  exact optimal_bandSet_mono t₁ t₂ w₁ w₂ ht₂ ht hw₁ hw₂ he₁ he₂

end TwelveSeats.MomentBandSupport

-- Source: MomentChebyshevBridge.lean

/-! Exact connection between the general dual-certificate criterion and the
reported Chebyshev threshold. Candidate feasibility remains an explicit
hypothesis and is not established by this file. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentChebyshevBridge
open TwelveSeats.MomentGeneralDual

private theorem residual_eq_eval (m : ℕ) (p : Polynomial ℝ)
    (hd : p.natDegree = m) (hm : p.Monic) (x : ℝ) :
    MomentGeneralDual.residual m (fun i => -p.coeff i) x = p.eval x := by
  have hc : p.coeff m = 1 := by rw [← hd]; exact hm.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_mul]
  unfold MomentGeneralDual.residual
  simp only [neg_mul, Finset.sum_neg_distrib]
  have hs : (∑ i : Fin m, p.coeff i * x^(i : ℕ)) =
      ∑ i ∈ Finset.range m, p.coeff i * x^i :=
    Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x^i) m
  rw [hs]
  ring

theorem threshold_support (m : ℕ) (a : Fin m → ℝ) (γ x : ℝ)
    (_hγ : 0 ≤ γ) :
    threshold m a γ x ≠ 0 ↔ γ < |MomentGeneralDual.residual m a x| := by
  by_cases hp : γ < MomentGeneralDual.residual m a x
  · simp only [threshold, hp, ite_true]
    constructor
    · intro _
      exact hp.trans_le (le_abs_self _)
    · intro _
      norm_num
  · by_cases hn : MomentGeneralDual.residual m a x < -γ
    · simp only [threshold, hp, hn, ite_false, ite_true]
      constructor
      · intro _
        have h := neg_le_abs (MomentGeneralDual.residual m a x)
        linarith
      · intro _
        norm_num
    · simp only [threshold, hp, hn, ite_false, ne_eq, not_true_eq_false, false_iff, not_lt]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

def chebyshevPolynomial (m : ℕ) (κ : ℝ) : Polynomial ℝ :=
  Polynomial.C (((2 : ℝ)^m)⁻¹) *
    (Polynomial.Chebyshev.U ℝ (m : ℤ) -
      Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2))

def chebyshevNumerator (m : ℕ) (κ x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
    κ^2 * (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x

/-- The candidate residual is monic of the requested order, including order one. -/
theorem chebyshev_monic (m : ℕ) (κ : ℝ) (horder : 1 ≤ m) :
    (chebyshevPolynomial m κ).natDegree = m ∧
      (chebyshevPolynomial m κ).Monic := by
  have hsmall :
      (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).degree < (m : WithBot ℕ) := by
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        have e : (((n+2 : ℕ) : ℤ)-2) = (n : ℤ) := by omega
        rw [show (↑(n+1+1) : ℤ)-2 = (n : ℤ) from by omega,
          Polynomial.Chebyshev.degree_U_natCast]
        norm_cast
        omega
  have hlow :
      (Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).degree <
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).degree := by
    rw [Polynomial.Chebyshev.degree_U_natCast]
    by_cases hk : κ^2 = 0
    · simp [hk]
    · rw [Polynomial.degree_C_mul hk]
      exact hsmall
  have hsub :
      (Polynomial.Chebyshev.U ℝ (m : ℤ) -
        Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).degree =
          (m : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlow,
      Polynomial.Chebyshev.degree_U_natCast]
  have hpow : (2 : ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · apply Polynomial.natDegree_eq_of_degree_eq_some
    unfold chebyshevPolynomial
    rw [Polynomial.degree_C_mul (inv_ne_zero hpow), hsub]
  · unfold Polynomial.Monic chebyshevPolynomial
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_sub_of_degree_lt hlow,
      Polynomial.Chebyshev.leadingCoeff_U_natCast, inv_mul_cancel₀ hpow]

theorem chebyshev_residual_eval (m : ℕ) (κ x : ℝ) (horder : 1 ≤ m) :
    MomentGeneralDual.residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x =
      (chebyshevPolynomial m κ).eval x := by
  obtain ⟨hd, hm⟩ := chebyshev_monic m κ horder
  exact residual_eq_eval m _ hd hm x

theorem chebyshev_support (m : ℕ) (κ x : ℝ) (hk : 0 ≤ κ)
    (hd : (chebyshevPolynomial m κ).natDegree = m)
    (hm : (chebyshevPolynomial m κ).Monic) :
    threshold m (fun i => -(chebyshevPolynomial m κ).coeff i)
      (2*κ/(2:ℝ)^m) x ≠ 0 ↔ 2*κ < |chebyshevNumerator m κ x| := by
  have hpow : (0 : ℝ) < 2^m := by positivity
  rw [threshold_support _ _ _ _ (by positivity),
      residual_eq_eval _ _ hd hm]
  simp only [chebyshevPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, chebyshevNumerator]
  have heq (z : ℝ) : |((2 : ℝ)^m)⁻¹ * z| = |z| / 2^m := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpow), div_eq_mul_inv]
    ring
  rw [heq]
  exact (div_lt_div_iff_of_pos_right hpow)

theorem conditional_chebyshev_support_nesting (m : ℕ) (κ₁ κ₂ x : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ κ₂) (hk : κ₂ ≤ κ₁) (hk₁ : κ₁ ≤ 1)
    (hd₁ : (chebyshevPolynomial m κ₁).natDegree = m)
    (hm₁ : (chebyshevPolynomial m κ₁).Monic)
    (hd₂ : (chebyshevPolynomial m κ₂).natDegree = m)
    (hm₂ : (chebyshevPolynomial m κ₂).Monic)
    (active : threshold m (fun i => -(chebyshevPolynomial m κ₁).coeff i)
      (2*κ₁/(2:ℝ)^m) x ≠ 0) :
    threshold m (fun i => -(chebyshevPolynomial m κ₂).coeff i)
      (2*κ₂/(2:ℝ)^m) x ≠ 0 := by
  rw [chebyshev_support m κ₁ x (by linarith) hd₁ hm₁] at active
  rw [chebyshev_support m κ₂ x hk₂ hd₂ hm₂]
  exact TwelveSeats.MomentBandSupport.chebyshev_support_nesting
    (m : ℤ) x κ₁ κ₂ hx hk₂ hk hk₁ active

/-- All positive orders have nested Chebyshev threshold supports; feasibility
of those thresholds as moment optimizers is still a separate obligation. -/
theorem chebyshev_support_nesting (m : ℕ) (horder : 1 ≤ m) (κ₁ κ₂ x : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ κ₂) (hk : κ₂ ≤ κ₁) (hk₁ : κ₁ ≤ 1)
    (active : threshold m (fun i => -(chebyshevPolynomial m κ₁).coeff i)
      (2*κ₁/(2:ℝ)^m) x ≠ 0) :
    threshold m (fun i => -(chebyshevPolynomial m κ₂).coeff i)
      (2*κ₂/(2:ℝ)^m) x ≠ 0 := by
  obtain ⟨hd₁, hm₁⟩ := chebyshev_monic m κ₁ horder
  obtain ⟨hd₂, hm₂⟩ := chebyshev_monic m κ₂ horder
  exact conditional_chebyshev_support_nesting m κ₁ κ₂ x hx hk₂ hk hk₁
    hd₁ hm₁ hd₂ hm₂ active

/-- Once the explicitly stated mass and lower-moment feasibility checks hold,
the Chebyshev threshold is a global optimizer for every positive order. -/
theorem feasible_chebyshev_is_optimal (m : ℕ) (κ T : ℝ) (hk : 0 ≤ κ)
    (hz : Feasible m T (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)))
    (f : ℝ → ℝ) (hf : Feasible m T f) :
    |moment f m| ≤ moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) m := by
  exact feasible_threshold_is_optimal m _ _ T (by positivity) hz f hf

/-- The same optimizer also dominates every feasible density whose mass is
at most the budget, provided the candidate uses the full budget. -/
theorem feasible_chebyshev_budget_is_optimal (m : ℕ) (κ T : ℝ) (hk : 0 ≤ κ)
    (hz : Feasible m T (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)))
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) m := by
  exact feasible_threshold_budget_is_optimal m _ _ T (by positivity) hz f hf

/-- For optimality, only the candidate's explicit mass and lower-moment
equations remain to be checked. Its objective value is a separate calculation;
boundedness and interval integrability hold automatically. -/
theorem chebyshev_optimal_from_moments (m : ℕ) (κ T : ℝ) (hk : 0 ≤ κ)
    (hmass : mass (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) = T)
    (hmoments : ∀ k < m, moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) k = 0)
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) m := by
  apply feasible_chebyshev_budget_is_optimal m κ T hk
  · exact threshold_feasible_of_mass_moments _ _ _ _ hmass hmoments
  · exact hf

end TwelveSeats.MomentChebyshevBridge

-- Source: MomentChebyshevParity.lean

/-! Symmetry consequences of the reported all-order Chebyshev candidate.
These establish the parity-forced zero moments, not all moment constraints. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentChebyshevParity
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevBridge

def candidate (m : ℕ) (κ : ℝ) : ℝ → ℝ :=
  threshold m (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)

private theorem u_minus_two_parity (m : ℕ) (horder : 1 ≤ m) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval (-x) =
      (-1:ℝ)^m * (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      have hidx : ((↑(n+1+1) : ℤ)-2) = (n : ℤ) := by omega
      rw [hidx, Polynomial.Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast]
      simp [pow_add]

theorem numerator_parity (m : ℕ) (horder : 1 ≤ m) (κ x : ℝ) :
    chebyshevNumerator m κ (-x) = (-1:ℝ)^m * chebyshevNumerator m κ x := by
  unfold chebyshevNumerator
  rw [Polynomial.Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast,
    u_minus_two_parity m horder]
  ring

private theorem polynomial_parity (m : ℕ) (horder : 1 ≤ m) (κ x : ℝ) :
    (chebyshevPolynomial m κ).eval (-x) =
      (-1:ℝ)^m * (chebyshevPolynomial m κ).eval x := by
  have h := numerator_parity m horder κ x
  unfold chebyshevNumerator at h
  simp only [chebyshevPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub]
  rw [h]
  ring

private theorem residual_parity (m : ℕ) (horder : 1 ≤ m) (κ x : ℝ) :
    TwelveSeats.MomentGeneralDual.residual m
        (fun i => -(chebyshevPolynomial m κ).coeff i) (-x) =
      (-1:ℝ)^m * TwelveSeats.MomentGeneralDual.residual m
        (fun i => -(chebyshevPolynomial m κ).coeff i) x := by
  rw [chebyshev_residual_eval m κ (-x) horder,
    chebyshev_residual_eval m κ x horder, polynomial_parity m horder]

theorem candidate_even (m : ℕ) (horder : 1 ≤ m) (hm : Even m) (κ x : ℝ) :
    candidate m κ (-x) = candidate m κ x := by
  have h := residual_parity m horder κ x
  rw [hm.neg_one_pow] at h
  simp only [one_mul] at h
  simp only [candidate, threshold, h]

theorem candidate_odd (m : ℕ) (horder : 1 ≤ m) (hm : Odd m)
    (κ x : ℝ) (hk : 0 ≤ κ) : candidate m κ (-x) = -candidate m κ x := by
  have h := residual_parity m horder κ x
  rw [hm.neg_one_pow] at h
  simp only [neg_one_mul] at h
  have hg : 0 ≤ 2*κ/(2:ℝ)^m := by positivity
  simp only [candidate, threshold, h]
  split_ifs <;> norm_num <;> linarith

private theorem odd_integral_zero (g : ℝ → ℝ) (hodd : ∀ x, g (-x) = -g x) :
    (∫ x in (-1:ℝ)..1, g x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := (1:ℝ)) g
  simp only [neg_neg] at h
  simp_rw [hodd, intervalIntegral.integral_neg] at h
  linarith

/-- Even order has an even candidate, so every odd lower moment vanishes. -/
theorem odd_moment_of_even_order (m k : ℕ) (horder : 1 ≤ m)
    (hm : Even m) (hk : Odd k) (κ : ℝ) : moment (candidate m κ) k = 0 := by
  unfold moment
  apply odd_integral_zero
  intro x
  rw [neg_pow, hk.neg_one_pow, candidate_even m horder hm κ x]
  ring

/-- Odd order has an odd candidate, so every even lower moment vanishes. -/
theorem even_moment_of_odd_order (m k : ℕ) (horder : 1 ≤ m)
    (hm : Odd m) (hk : Even k) (κ : ℝ) (hκ : 0 ≤ κ) :
    moment (candidate m κ) k = 0 := by
  unfold moment
  apply odd_integral_zero
  intro x
  rw [neg_pow, hk.neg_one_pow, candidate_odd m horder hm κ x hκ]
  ring

/-- Only lower moments whose parity agrees with the objective order need to be
checked explicitly; all other lower moments vanish by symmetry. -/
theorem lower_moments_from_matching_parity (m : ℕ) (horder : 1 ≤ m) (κ : ℝ)
    (hκ : 0 ≤ κ)
    (hmatch : ∀ k < m, (Even m ↔ Even k) → moment (candidate m κ) k = 0) :
    ∀ k < m, moment (candidate m κ) k = 0 := by
  intro k hk
  by_cases hm : Even m
  · by_cases hke : Even k
    · exact hmatch k hk (by simp [hm, hke])
    · exact odd_moment_of_even_order m k horder hm
        (Nat.not_even_iff_odd.mp hke) κ
  · by_cases hke : Even k
    · exact even_moment_of_odd_order m k horder
        (Nat.not_even_iff_odd.mp hm) hke κ hκ
    · exact hmatch k hk (by simp [hm, hke])

/-- Global optimality follows from the candidate's mass and its
same-parity lower moments. The exact value of the objective remains separate. -/
theorem chebyshev_optimal_from_matching_moments (m : ℕ) (horder : 1 ≤ m)
    (κ T : ℝ) (hκ : 0 ≤ κ)
    (hmass : mass (candidate m κ) = T)
    (hmatch : ∀ k < m, (Even m ↔ Even k) → moment (candidate m κ) k = 0)
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (candidate m κ) m := by
  have hmoments := lower_moments_from_matching_parity m horder κ hκ hmatch
  exact chebyshev_optimal_from_moments m κ T hκ hmass hmoments f hf

end TwelveSeats.MomentChebyshevParity

-- Source: MomentInteriorKappaSamples.lean

/-! Sampling values of the two-term Chebyshev numerator at the zeros of
`U_m`, and the strict endpoint threshold bound for interior budgets. -/

noncomputable section
namespace TwelveSeats.MomentInteriorKappaSamples

open TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentChebyshevParity

def gridAngle (m j : ℕ) : ℝ := Real.pi * j / m
def gridPoint (m j : ℕ) : ℝ := Real.cos (gridAngle m j)

theorem numerator_at_grid {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) (hjm : j < m)
    (κ : ℝ) :
    chebyshevNumerator m κ (gridPoint m j) =
      (-1:ℝ)^j * (1+κ^2) := by
  let θ := gridAngle m j
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hjR : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjmR : (j:ℝ) < m := by exact_mod_cast hjm
  have hθ0 : 0 < θ := by
    dsimp [θ, gridAngle]
    exact div_pos (mul_pos Real.pi_pos hjR) hmR
  have hθπ : θ < Real.pi := by
    dsimp [θ, gridAngle]
    rw [div_lt_iff₀ hmR]
    exact mul_lt_mul_of_pos_left hjmR Real.pi_pos
  have hmθ : (m:ℝ)*θ = (j:ℝ)*Real.pi := by
    dsimp [θ, gridAngle]
    have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
    field_simp
  have hplus : ((m+1:ℕ):ℝ)*θ = (j:ℝ)*Real.pi+θ := by
    calc
      ((m+1:ℕ):ℝ)*θ = ((m:ℝ)+1)*θ := by norm_num
      _ = (m:ℝ)*θ+θ := by ring
      _ = (j:ℝ)*Real.pi+θ := by rw [hmθ]
  have hminus : ((m:ℝ)-1)*θ = (j:ℝ)*Real.pi-θ := by
    calc
      ((m:ℝ)-1)*θ = (m:ℝ)*θ-θ := by ring
      _ = (j:ℝ)*Real.pi-θ := by rw [hmθ]
  have hsinPlus : Real.sin (((m+1:ℕ):ℝ)*θ) = (-1:ℝ)^j*Real.sin θ := by
    rw [hplus, add_comm, Real.sin_add_nat_mul_pi]
  have hsinMinus : Real.sin ((j:ℝ)*Real.pi-θ) =
      (-1:ℝ)^j * (-Real.sin θ) := by
    have heq : (j:ℝ)*Real.pi-θ = -θ+(j:ℝ)*Real.pi := by ring
    rw [heq, Real.sin_add_nat_mul_pi, Real.sin_neg]
  have hUm := Polynomial.Chebyshev.U_real_cos θ (m:ℤ)
  have hUmIndex : ((m:ℤ)+1:ℝ) = ((m+1:ℕ):ℝ) := by push_cast; ring
  rw [hUmIndex, hsinPlus] at hUm
  have hsne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hUmval : (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval (Real.cos θ) = (-1:ℝ)^j :=
    mul_right_cancel₀ hsne hUm
  have hUm2 := Polynomial.Chebyshev.U_real_cos θ ((m:ℤ)-2)
  have hUm2Index : ((↑((m:ℤ)-2):ℝ)+1) = (m:ℝ)-1 := by push_cast; ring
  rw [hUm2Index, hminus, hsinMinus] at hUm2

  have hUm2val :
      (Polynomial.Chebyshev.U ℝ ((m:ℤ)-2)).eval (Real.cos θ) = -(-1:ℝ)^j := by
    have heq : ((-1:ℝ)^j * (-Real.sin θ)) = (-(-1:ℝ)^j) * Real.sin θ := by ring
    rw [heq] at hUm2
    exact mul_right_cancel₀ hsne hUm2
  change chebyshevNumerator m κ (Real.cos θ) = _
  rw [chebyshevNumerator, hUmval, hUm2val]
  ring

theorem numerator_at_one (m : ℕ) (κ : ℝ) :
    chebyshevNumerator m κ 1 = (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
  rw [chebyshevNumerator, Polynomial.Chebyshev.U_eval_one,
    Polynomial.Chebyshev.U_eval_one]
  push_cast
  ring

theorem numerator_grid_above_threshold {m j : ℕ} (hm : 2 ≤ m)
    (hj : 1 ≤ j) (hjm : j < m) (κ : ℝ)
    (_hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ (gridPoint m j)| := by
  rw [numerator_at_grid hm hj hjm κ, abs_mul]
  have hsign : |(-1:ℝ)^j| = 1 := by norm_num
  rw [hsign, abs_of_nonneg (by positivity : 0 ≤ (1+κ^2:ℝ))]
  have hneq : κ ≠ 1 := ne_of_lt hκ1
  have hsquare : 0 < (1-κ)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq.symm)
  nlinarith

theorem numerator_at_negative_one {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) :
    chebyshevNumerator m κ (-1) =
      (-1:ℝ)^m * ((m:ℝ)+1-κ^2*((m:ℝ)-1)) := by
  rw [numerator_parity m hm κ 1, numerator_at_one]


theorem numerator_endpoint_above_threshold {m : ℕ} (hm : 2 ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ 1| := by
  rw [numerator_at_one]
  have hm' : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hf : (m:ℝ)+1-κ^2*((m:ℝ)-1)-2*κ =
      (1-κ)*(((m:ℝ)-1)*κ+((m:ℝ)+1)) := by ring
  have hfirst : 0 < 1-κ := sub_pos.mpr hκ1
  have hsecond : 0 < ((m:ℝ)-1)*κ+((m:ℝ)+1) := by positivity
  have hpos : 2*κ < (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
    have hprod := mul_pos hfirst hsecond
    linarith [hf]

  rw [abs_of_pos (by linarith)]
  exact hpos

theorem numerator_negative_endpoint_above_threshold {m : ℕ} (hm : 2 ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ (-1)| := by
  have hpar := numerator_parity m (by omega) κ 1
  rw [hpar, abs_mul]
  have hone : |(-1:ℝ)^m| = 1 := by norm_num
  rw [hone]
  simpa using numerator_endpoint_above_threshold hm κ hκ hκ1




end TwelveSeats.MomentInteriorKappaSamples
end

-- Source: MomentInteriorKappaRoots.lean

/-! Existence of each horizontal threshold crossing on the adjacent cosine
mesh intervals for the general interior-budget candidate numerator. -/

noncomputable section
namespace TwelveSeats.MomentInteriorKappaRoots

open TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentChebyshevBridge

theorem gridPoint_succ_lt {m j : ℕ} (hm : 0 < m) (hjm : j < m) :
    gridPoint m (j+1) < gridPoint m j := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hjn : j+1 ≤ m := by omega
  have hangle : gridAngle m j < gridAngle m (j+1) := by
    unfold gridAngle
    rw [div_lt_div_iff_of_pos_right hmR]
    exact mul_lt_mul_of_pos_left
      (by exact_mod_cast (Nat.lt_succ_self j)) Real.pi_pos
  have hangle0 : 0 ≤ gridAngle m j := by unfold gridAngle; positivity
  have hangle1pi : gridAngle m (j+1) ≤ Real.pi := by
    unfold gridAngle
    rw [div_le_iff₀ hmR]
    have hjn' : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast hjn
    exact mul_le_mul_of_nonneg_left hjn' Real.pi_pos.le
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hangle0 hangle1pi hangle

private theorem gridPoint_zero (m : ℕ) : gridPoint m 0 = 1 := by
  simp [gridPoint, gridAngle]

private theorem gridPoint_last {m : ℕ} (hm : 0 < m) : gridPoint m m = -1 := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [gridPoint, gridAngle]
  have hangle : Real.pi * (m:ℝ) / (m:ℝ) = Real.pi := by field_simp
  rw [hangle, Real.cos_pi]

private theorem numerator_one_pos {m : ℕ} (hm : 2 ≤ m) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    0 < chebyshevNumerator m κ 1 := by
  rw [numerator_at_one]
  have hsq : κ^2 < 1 := by
    have hprod := mul_pos (sub_pos.mpr hκ1) (by linarith : 0 < 1+κ)
    nlinarith
  have hmpos : 0 < (m:ℝ)-1 := by
    have hmn : 1 < m := by omega
    have hmnR : (1:ℝ) < (m:ℝ) := by exact_mod_cast hmn
    linarith
  have hfactor : (m:ℝ)+1-κ^2*((m:ℝ)-1)-2 =
      ((m:ℝ)-1)*(1-κ^2) := by ring
  have hprod := mul_pos hmpos (sub_pos.mpr hsq)
  have hp2 : 2 < (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
    linarith [hfactor, hprod]
  linarith


private theorem signed_grid_value {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < (-1:ℝ)^j * chebyshevNumerator m κ (gridPoint m j) := by
  by_cases hj0 : j = 0
  · subst j
    rw [gridPoint_zero, pow_zero]
    have hp := numerator_endpoint_above_threshold hm κ hκ hκ1
    have hpos := numerator_one_pos hm κ hκ hκ1
    simpa [abs_of_pos hpos] using hp
  · by_cases hjm' : j = m
    · subst j
      have hp := numerator_endpoint_above_threshold hm κ hκ hκ1
      have hpos := numerator_one_pos hm κ hκ hκ1
      have hpar := numerator_at_negative_one (m := m) (by omega) κ
      have hpow : ((-1:ℝ)^m)^2 = 1 := by
        rw [← pow_mul]
        norm_num
      have hval :
          (-1:ℝ)^m * chebyshevNumerator m κ (-1) =
            chebyshevNumerator m κ 1 := by
        rw [hpar, numerator_at_one]
        calc
          (-1:ℝ)^m * ((-1:ℝ)^m *
              ((m:ℝ)+1-κ^2*((m:ℝ)-1))) =
              (((-1:ℝ)^m)^2) *
                ((m:ℝ)+1-κ^2*((m:ℝ)-1)) := by ring
          _ = ((m:ℝ)+1-κ^2*((m:ℝ)-1)) := by rw [hpow]; ring
      rw [gridPoint_last (by omega), hval]
      simpa [abs_of_pos hpos] using hp
    · have hjpos : 1 ≤ j := by omega
      have hjlt : j < m := by omega
      rw [numerator_at_grid hm hjpos hjlt κ]
      have hpow : ((-1:ℝ)^j)^2 = 1 := by
        rw [← pow_mul]
        norm_num
      have hneq : κ ≠ 1 := ne_of_lt hκ1
      have hsq : 0 < (1-κ)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq.symm)
      have hsign : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by
        calc
          (-1:ℝ)^j * (-1:ℝ)^j = ((-1:ℝ)^j)^2 := by ring
          _ = 1 := hpow
      have hval :
          (-1:ℝ)^j * ((-1:ℝ)^j * (1+κ^2)) = 1+κ^2 := by
        rw [← mul_assoc, hsign]
        ring


      rw [hval]
      nlinarith

theorem grid_sign_by_parity {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (((-1:ℝ)^j = 1) →
      2*κ < chebyshevNumerator m κ (gridPoint m j)) ∧
    (((-1:ℝ)^j = -1) →
      chebyshevNumerator m κ (gridPoint m j) < -2*κ) := by
  have hs := signed_grid_value (m := m) (j := j) hm hjm κ hκ hκ1
  constructor
  · intro hp
    rw [hp] at hs
    simpa using hs
  · intro hp
    rw [hp] at hs
    linarith

private theorem grid_point_outside_threshold {m j : ℕ} (hm : 2 ≤ m)
    (hjm : j ≤ m) (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    chebyshevNumerator m κ (gridPoint m j) < -2*κ ∨
      2*κ < chebyshevNumerator m κ (gridPoint m j) := by
  have hs := signed_grid_value (m := m) (j := j) hm hjm κ hκ hκ1
  rcases neg_one_pow_eq_or ℝ j with hpos | hneg
  · rw [hpos] at hs
    exact Or.inr (by simpa using hs)
  · rw [hneg] at hs
    exact Or.inl (by linarith)

/-- Every level in the closed threshold band is achieved on each adjacent

cosine mesh interval. At κ=0 the two threshold levels coincide; this theorem
still gives the same root for both requests. -/
theorem exists_level_root {m j : ℕ} (hm : 2 ≤ m) (hjm : j < m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    ∃ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      chebyshevNumerator m κ x = level := by
  have horder : gridPoint m (j+1) ≤ gridPoint m j :=
    (gridPoint_succ_lt (by omega) hjm).le
  have hcont : Continuous (fun x : ℝ => chebyshevNumerator m κ x) := by
    unfold chebyshevNumerator
    fun_prop
  have hbasej := signed_grid_value (m := m) (j := j) hm (by omega) κ hκ hκ1
  have hbasej1 := signed_grid_value (m := m) (j := j+1) hm (by omega) κ hκ hκ1
  have hbase_even_case :
      (-1:ℝ)^j = 1 →
      chebyshevNumerator m κ (gridPoint m j) > level ∧
      chebyshevNumerator m κ (gridPoint m (j+1)) < level := by
    intro hp
    have hn : (-1:ℝ)^(j+1) = -1 := by rw [pow_succ, hp]; norm_num
    rw [hp] at hbasej
    rw [hn] at hbasej1
    constructor <;> nlinarith
  have hbase_odd_case :
      (-1:ℝ)^j = -1 →
      chebyshevNumerator m κ (gridPoint m j) < level ∧
      chebyshevNumerator m κ (gridPoint m (j+1)) > level := by
    intro hp
    have hn : (-1:ℝ)^(j+1) = 1 := by rw [pow_succ, hp]; norm_num
    rw [hp] at hbasej
    rw [hn] at hbasej1
    constructor <;> nlinarith
  rcases neg_one_pow_eq_or ℝ j with hp | hp
  · obtain ⟨hb, ha⟩ := hbase_even_case hp
    have hmem : level ∈ Set.Icc
        (chebyshevNumerator m κ (gridPoint m (j+1)))
        (chebyshevNumerator m κ (gridPoint m j)) := ⟨ha.le, hb.le⟩
    have him := (intermediate_value_Icc horder hcont.continuousOn) hmem
    rcases him with ⟨x, hx, hfx⟩
    have hleft : x ≠ gridPoint m (j+1) := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j+1) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m (j+1)) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    have hright : x ≠ gridPoint m j := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m j) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 hleft.symm,
      lt_of_le_of_ne hx.2 hright⟩, hfx⟩

  · obtain ⟨hb, ha⟩ := hbase_odd_case hp
    have hmem : level ∈ Set.Icc
        (chebyshevNumerator m κ (gridPoint m j))
        (chebyshevNumerator m κ (gridPoint m (j+1))) := ⟨hb.le, ha.le⟩
    have him := (intermediate_value_Icc' horder hcont.continuousOn) hmem

    rcases him with ⟨x, hx, hfx⟩
    have hleft : x ≠ gridPoint m (j+1) := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j+1) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m (j+1)) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    have hright : x ≠ gridPoint m j := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m j) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 hleft.symm,
      lt_of_le_of_ne hx.2 hright⟩, hfx⟩



/-- Both threshold levels are crossed strictly inside every mesh interval;
when κ=0 these are the same level and the two witnesses may coincide. -/
theorem exists_both_threshold_roots {m j : ℕ} (hm : 2 ≤ m) (hjm : j < m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (∃ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      chebyshevNumerator m κ x = 2*κ) ∧
    (∃ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      chebyshevNumerator m κ x = -2*κ) := by
  constructor
  · exact exists_level_root hm hjm κ (2*κ) hκ hκ1
      ⟨by linarith, le_rfl⟩
  · exact exists_level_root hm hjm κ (-2*κ) hκ hκ1
      ⟨le_rfl, by linarith⟩





end TwelveSeats.MomentInteriorKappaRoots
end

-- Source: MomentSelectedMeshRoots.lean

/-! Each mesh cell supplies one upper-half-plane root of the product of the
selected sparse factors. Root counting and moment integrals remain separate. -/
noncomputable section
namespace TwelveSeats.MomentSelectedMeshRoots
open TwelveSeats.MomentCosineCells TwelveSeats.MomentChosenRootExistence
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentInteriorKappaRoots
  TwelveSeats.MomentJoukowskiRealRoots TwelveSeats.MomentSparseRootCoeffs

theorem selected_upper_root (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) (j : Fin m) :
    ∃ z : ℂ, z.re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < z.im ∧
      (plusPoly m (κ:ℂ) * minusPoly m (κ:ℂ)).IsRoot z := by
  have hk2 : κ^2 < 1 := by nlinarith
  rcases neg_one_pow_eq_or ℝ j.val with heven | hodd
  · obtain ⟨x, hx, hlevel⟩ := exists_level_root hm j.isLt κ (-2*κ) hκ hκ1
      ⟨le_rfl, by linarith⟩
    have hcell : x ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) := by
      change x ∈ Set.uIoo (gridPoint m j.val) (gridPoint m (j.val+1))
      rw [Set.uIoo_of_ge (gridPoint_succ_lt (by omega) j.isLt).le]
      exact hx
    have hreal : realNumerator m κ x = -2*κ := hlevel
    obtain ⟨z, hre, him, hroot⟩ :=
      negative_level_even_has_plus_upper_root m j.val κ x hm j.isLt hk2 hcell heven hreal
    refine ⟨z, ?_, him, ?_⟩
    · simpa [hre] using hcell
    · rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
      have := hroot
      rw [Polynomial.IsRoot.def] at this
      rw [this, zero_mul]
  · obtain ⟨x, hx, hlevel⟩ := exists_level_root hm j.isLt κ (2*κ) hκ hκ1
      ⟨by linarith, le_rfl⟩
    have hcell : x ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) := by
      change x ∈ Set.uIoo (gridPoint m j.val) (gridPoint m (j.val+1))
      rw [Set.uIoo_of_ge (gridPoint_succ_lt (by omega) j.isLt).le]
      exact hx
    have hreal : realNumerator m κ x = 2*κ := hlevel
    obtain ⟨z, hre, him, hroot⟩ :=
      positive_level_odd_has_minus_upper_root m j.val κ x hm j.isLt hk2 hcell hodd hreal
    refine ⟨z, ?_, him, ?_⟩
    · simpa [hre] using hcell
    · rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
      have := hroot
      rw [Polynomial.IsRoot.def] at this
      rw [this, mul_zero]

end TwelveSeats.MomentSelectedMeshRoots
end

-- Source: MomentCellDisjoint.lean

/-! Distinct cosine mesh cells are disjoint. -/
noncomputable section
namespace TwelveSeats.MomentCellDisjoint
open TwelveSeats.MomentCosineCells

theorem cell_index_unique {m : ℕ} (hm : 0 < m) (i j : Fin m) (x : ℝ)
    (hi : x ∈ Set.uIoo (partitionPoint m i.val) (partitionPoint m (i.val+1)))
    (hj : x ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1))) :
    i = j := by
  obtain ⟨_, _, _, ilow, ihigh⟩ := arccos_cell hm i.isLt x hi
  obtain ⟨_, _, _, jlow, jhigh⟩ := arccos_cell hm j.isLt x hj
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hsucc : i.val+1 ≤ j.val := by omega
    have hcast : ((i.val+1:ℕ):ℝ) ≤ j.val := by exact_mod_cast hsucc
    have hπ := mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
    linarith
  · exact heq
  · have hsucc : j.val+1 ≤ i.val := by omega
    have hcast : ((j.val+1:ℕ):ℝ) ≤ i.val := by exact_mod_cast hsucc
    have hπ := mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
    linarith

end TwelveSeats.MomentCellDisjoint
end

-- Source: MomentProductSplit.lean

/-! A root-counting bridge: one distinct upper root per mesh cell implies that
both sparse factors split and have simple roots. -/
noncomputable section
namespace TwelveSeats.MomentProductSplit
open TwelveSeats.MomentCosineCells TwelveSeats.MomentCellDisjoint
  TwelveSeats.MomentSparseRootCoeffs

private theorem split_simple_of_root_injection {α : Type*} [Fintype α]
    (p : Polynomial ℂ) (hp : p ≠ 0) (r : α → ℂ) (hinj : Function.Injective r)
    (hroot : ∀ i, p.IsRoot (r i)) (hdeg : p.natDegree = Fintype.card α) :
    p.Splits ∧ p.roots.Nodup := by
  classical
  have hsubset : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hroot i))
  have hcard : (Finset.univ.image r).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hlo : Fintype.card α ≤ p.roots.toFinset.card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hhi : p.roots.card ≤ Fintype.card α := by
    have h := Polynomial.card_roots' p
    simpa [hdeg] using h
  have hfin : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have heq : p.roots.card = p.natDegree := by omega
  refine ⟨Polynomial.splits_iff_card_roots.mpr heq, ?_⟩
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  omega

private theorem roots_eq_of_root_injection {α : Type*} [Fintype α]
    (p : Polynomial ℂ) (hp : p ≠ 0) (r : α → ℂ) (hinj : Function.Injective r)
    (hroot : ∀ i, p.IsRoot (r i)) (hdeg : p.natDegree = Fintype.card α) :
    p.roots = Finset.univ.val.map r := by
  classical
  have hnod : (Finset.univ.val.map r).Nodup := Finset.univ.nodup.map hinj
  have hle : Finset.univ.val.map r ≤ p.roots := by
    apply (Multiset.le_iff_subset hnod).mpr
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨a, _, rfl⟩
    exact (Polynomial.mem_roots hp).mpr (hroot a)
  have hcard : p.roots.card ≤ (Finset.univ.val.map r).card := by
    rw [Multiset.card_map]
    change p.roots.card ≤ (Finset.univ : Finset α).card
    rw [Finset.card_univ, ← hdeg]
    exact Polynomial.card_roots' p
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

def productPoly (m : ℕ) (κ : ℝ) : Polynomial ℂ :=
  plusPoly m (κ:ℂ) * minusPoly m (κ:ℂ)

private theorem product_degree (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) :
    (productPoly m κ).natDegree = 2*m+2 := by
  let hp := plus_monic_degree m (κ:ℂ) hm
  let hn := minus_monic_degree m (κ:ℂ) hm
  rw [productPoly, Polynomial.natDegree_mul hp.monic.ne_zero hn.monic.ne_zero,
    hp.natDegree_eq, hn.natDegree_eq]
  omega

private theorem product_conj (m : ℕ) (κ : ℝ) :
    (productPoly m κ).map (starRingEnd ℂ) = productPoly m κ := by
  simp [productPoly, plusPoly, minusPoly]

private theorem product_root_one (m : ℕ) (κ : ℝ) :
    (productPoly m κ).IsRoot 1 := by
  rw [Polynomial.IsRoot.def, productPoly, Polynomial.eval_mul, minus_eval]
  simp

private theorem product_root_neg_one (m : ℕ) (κ : ℝ) :
    (productPoly m κ).IsRoot (-1) := by
  rw [Polynomial.IsRoot.def, productPoly, Polynomial.eval_mul, plus_eval, minus_eval]
  rcases neg_one_pow_eq_or ℂ m with heven | hodd
  · rw [heven]
    ring
  · rw [hodd]
    ring

private def mirrored (z : ℂ) (b : Bool) : ℂ := if b then (starRingEnd ℂ) z else z
private def endpoint (b : Bool) : ℂ := if b then -1 else 1

private theorem mirrored_re (z : ℂ) (b : Bool) : (mirrored z b).re = z.re := by
  cases b <;> simp [mirrored]

private theorem mirrored_im_ne_zero (z : ℂ) (b : Bool) (h : 0 < z.im) :
    (mirrored z b).im ≠ 0 := by
  cases b <;> simp [mirrored] <;> linarith

private theorem endpoint_im (b : Bool) : (endpoint b).im = 0 := by
  cases b <;> simp [endpoint]

private theorem mirrored_bit_injective (z : ℂ) (h : 0 < z.im) :
    Function.Injective (mirrored z) := by
  intro a b heq
  cases a <;> cases b
  · rfl
  · have h' := congrArg Complex.im heq
    simp [mirrored] at h'
    linarith
  · have h' := congrArg Complex.im heq
    simp [mirrored] at h'
    linarith
  · rfl

private theorem endpoint_injective : Function.Injective endpoint := by
  intro a b heq
  cases a <;> cases b <;> simp_all [endpoint]
  all_goals
    have h := congrArg Complex.re heq
    norm_num at h

/-- Enumerate supplied upper roots, their conjugates, and both endpoints. -/
theorem supplied_upper_roots_index (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (upper : Fin m → ℂ)
    (hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) :
    ∃ all : (Fin m × Bool) ⊕ Bool → ℂ,
      (∀ j b, all (.inl (j,b)) = if b then (starRingEnd ℂ) (upper j) else upper j) ∧
      (∀ b, all (.inr b) = if b then -1 else 1) ∧
      Function.Injective all ∧ ∀ a, (productPoly m κ).IsRoot (all a) := by
  classical
  let all : (Fin m × Bool) ⊕ Bool → ℂ
    | .inl (j, b) => mirrored (upper j) b
    | .inr b => endpoint b
  have hinj : Function.Injective all := by
    intro a b hab
    cases a with
    | inl p =>
      cases b with
      | inl q =>
        rcases p with ⟨i, bi⟩
        rcases q with ⟨j, bj⟩
        have heq : mirrored (upper i) bi = mirrored (upper j) bj := hab
        have hre := congrArg Complex.re heq
        rw [mirrored_re, mirrored_re] at hre
        have hij : i = j := cell_index_unique (by omega) i j (upper i).re
          (hs i).1 (by simpa [hre] using (hs j).1)
        subst j
        have hb : bi = bj := mirrored_bit_injective (upper i) (hs i).2.1 heq
        subst bj
        rfl
      | inr e =>
        rcases p with ⟨i, bi⟩
        exfalso
        have heq : mirrored (upper i) bi = endpoint e := hab
        have hi := congrArg Complex.im heq
        rw [endpoint_im] at hi
        exact mirrored_im_ne_zero (upper i) bi (hs i).2.1 hi
    | inr e =>
      cases b with
      | inl q =>
        rcases q with ⟨j, bj⟩
        exfalso
        have heq : mirrored (upper j) bj = endpoint e := hab.symm
        have hi := congrArg Complex.im heq
        rw [endpoint_im] at hi
        exact mirrored_im_ne_zero (upper j) bj (hs j).2.1 hi
      | inr e' =>
        have heq : endpoint e = endpoint e' := hab
        have he : e = e' := endpoint_injective heq
        subst e'
        rfl
  have hroot : ∀ a, (productPoly m κ).IsRoot (all a) := by
    intro a
    cases a with
    | inl p =>
      rcases p with ⟨j, b⟩
      cases b
      · exact (hs j).2.2
      · have h := ((hs j).2.2).map (f := starRingEnd ℂ)
        simpa [all, mirrored, product_conj] using h
    | inr b =>
      cases b
      · exact product_root_one m κ
      · exact product_root_neg_one m κ
  refine ⟨all, ?_, ?_, hinj, hroot⟩
  · intro j b
    cases b <;> rfl
  · intro b
    cases b <;> rfl

/-- Enumerate selected upper roots, their conjugates, and both endpoints. -/
theorem sparse_product_root_index (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hupper : ∀ j : Fin m, ∃ z : ℂ,
      z.re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < z.im ∧ (productPoly m κ).IsRoot z) :
    ∃ (upper : Fin m → ℂ) (all : (Fin m × Bool) ⊕ Bool → ℂ),
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      (∀ j b, all (.inl (j,b)) = if b then (starRingEnd ℂ) (upper j) else upper j) ∧
      (∀ b, all (.inr b) = if b then -1 else 1) ∧
      Function.Injective all ∧ ∀ a, (productPoly m κ).IsRoot (all a) := by
  classical
  let upper : Fin m → ℂ := fun j => Classical.choose (hupper j)
  have hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j) :=
    fun j => Classical.choose_spec (hupper j)
  obtain ⟨all, hsides, hends, hinj, hroot⟩ :=
    supplied_upper_roots_index m κ hm upper hs
  exact ⟨upper, all, hs, hsides, hends, hinj, hroot⟩

/-- The supplied upper-half-plane roots exhaust the product's roots. -/
theorem sparse_product_indexed (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hupper : ∀ j : Fin m, ∃ z : ℂ,
      z.re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < z.im ∧ (productPoly m κ).IsRoot z) :
    ∃ (upper : Fin m → ℂ) (all : (Fin m × Bool) ⊕ Bool → ℂ),
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      (∀ j b, all (.inl (j,b)) = if b then (starRingEnd ℂ) (upper j) else upper j) ∧
      (∀ b, all (.inr b) = if b then -1 else 1) ∧
      (productPoly m κ).roots = Finset.univ.val.map all := by
  classical
  obtain ⟨upper, all, hs, hsides, hends, hinj, hroot⟩ :=
    sparse_product_root_index m κ hm hupper
  have hp : productPoly m κ ≠ 0 := by
    change plusPoly m (κ:ℂ) * minusPoly m (κ:ℂ) ≠ 0
    exact mul_ne_zero (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
      (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hd : (productPoly m κ).natDegree = Fintype.card ((Fin m × Bool) ⊕ Bool) := by
    rw [product_degree m κ hm]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  exact ⟨upper, all, hs, hsides, hends,
    roots_eq_of_root_injection (productPoly m κ) hp all hinj hroot hd⟩

theorem supplied_upper_roots_enumerate (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (upper : Fin m → ℂ)
    (hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) :
    ∃ all : (Fin m × Bool) ⊕ Bool → ℂ,
      (∀ j b, all (.inl (j,b)) = if b then (starRingEnd ℂ) (upper j) else upper j) ∧
      (∀ b, all (.inr b) = if b then -1 else 1) ∧
      (productPoly m κ).roots = Finset.univ.val.map all := by
  obtain ⟨all, hsides, hends, hinj, hroot⟩ := supplied_upper_roots_index m κ hm upper hs
  have hp : productPoly m κ ≠ 0 := by
    change plusPoly m (κ:ℂ) * minusPoly m (κ:ℂ) ≠ 0
    exact mul_ne_zero (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
      (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hd : (productPoly m κ).natDegree = Fintype.card ((Fin m × Bool) ⊕ Bool) := by
    rw [product_degree m κ hm]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  exact ⟨all, hsides, hends,
    roots_eq_of_root_injection (productPoly m κ) hp all hinj hroot hd⟩

/-- The assumption supplies one upper-half-plane root in each mesh cell. -/
theorem sparse_product_split_simple (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hupper : ∀ j : Fin m, ∃ z : ℂ,
      z.re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < z.im ∧ (productPoly m κ).IsRoot z) :
    (productPoly m κ).Splits ∧ (productPoly m κ).roots.Nodup := by
  obtain ⟨upper, all, hs, hsides, hends, hinj, hroot⟩ :=
    sparse_product_root_index m κ hm hupper
  have hp : productPoly m κ ≠ 0 := by
    change plusPoly m (κ:ℂ) * minusPoly m (κ:ℂ) ≠ 0
    exact mul_ne_zero (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
      (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  apply split_simple_of_root_injection (productPoly m κ) hp all hinj hroot
  rw [product_degree m κ hm]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem both_sparse_factors_split (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hupper : ∀ j : Fin m, ∃ z : ℂ,
      z.re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < z.im ∧ (productPoly m κ).IsRoot z) :
    (plusPoly m (κ:ℂ)).Splits ∧ (minusPoly m (κ:ℂ)).Splits := by
  have h := (sparse_product_split_simple m κ hm hupper).1
  have hp := (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hn := (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  exact (Polynomial.splits_mul hp hn).mp h

end TwelveSeats.MomentProductSplit
end

-- Source: MomentSparseRootPowers.lean

/-! Newton identities turn equality of low elementary symmetric functions
into equality of low positive power sums. This remains an algebraic step,
not a proof of the continuous moment constraints. -/
noncomputable section
namespace TwelveSeats.MomentSparseRootPowers
open TwelveSeats.MomentSparseRootCoeffs

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

def elementary (f : σ → ℂ) (k : ℕ) : ℂ :=
  MvPolynomial.aeval f (MvPolynomial.esymm σ ℂ k)

def powerSum (f : σ → ℂ) (k : ℕ) : ℂ :=
  MvPolynomial.aeval f (MvPolynomial.psum σ ℂ k)

private theorem elementary_multiset (f : σ → ℂ) (k : ℕ) :
    elementary f k = (Finset.univ.val.map f).esymm k := by
  exact MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℂ k f

private theorem newton (f : σ → ℂ) (k : ℕ) (hk : 0 < k) :
    powerSum f k = (-1)^(k+1) * k * elementary f k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1)^a.1 * elementary f a.1 * powerSum f a.2 := by
  have h := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum σ ℂ k hk)
  simpa only [powerSum, elementary, map_sub, map_mul, map_pow, map_sum,
    map_neg, map_one, map_natCast] using h

theorem low_powers_equal (f : σ → ℂ) (g : τ → ℂ) (B : ℕ)
    (he : ∀ i ≤ B, elementary f i = elementary g i) :
    ∀ k, 0 < k → k ≤ B → powerSum f k = powerSum g k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkB
    rw [newton f k hk, newton g k hk, he k hkB]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hfilter := Finset.mem_filter.mp ha
    have hdiag := Finset.mem_antidiagonal.mp hfilter.1
    have hlo : 0 < a.1 := hfilter.2.1
    have hhi : a.1 < k := hfilter.2.2
    rw [he a.1 (by omega), ih a.2 (by omega) (by omega) (by omega)]

theorem low_root_powers_equal (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hplus : (plusPoly m κ).Splits) (hminus : (minusPoly m κ).Splits)
    (k : ℕ) (hk : 0 < k) (hkB : k ≤ m-1) :
    ((plusPoly m κ).roots.map (fun z => z^k)).sum =
      ((minusPoly m κ).roots.map (fun z => z^k)).sum := by
  let L := (plusPoly m κ).roots.toList
  let R := (minusPoly m κ).roots.toList
  let f : Fin L.length → ℂ := L.get
  let g : Fin R.length → ℂ := R.get
  have hf : Finset.univ.val.map f = (plusPoly m κ).roots := by
    rw [Fin.univ_val_map]
    change (List.ofFn L.get : Multiset ℂ) = _
    rw [List.ofFn_get]
    exact Multiset.coe_toList _
  have hg : Finset.univ.val.map g = (minusPoly m κ).roots := by
    rw [Fin.univ_val_map]
    change (List.ofFn R.get : Multiset ℂ) = _
    rw [List.ofFn_get]
    exact Multiset.coe_toList _
  have he : ∀ i ≤ m-1, elementary f i = elementary g i := by
    intro i hi
    rw [elementary_multiset, elementary_multiset, hf, hg]
    exact low_root_esymm_equal m κ hm hplus hminus i hi
  have heq := low_powers_equal f g (m-1) he k hk hkB
  have hpf : powerSum f k = ((plusPoly m κ).roots.map (fun z => z^k)).sum := by
    rw [← hf]
    simp only [powerSum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X,
      Multiset.map_map]
    rfl
  have hpg : powerSum g k = ((minusPoly m κ).roots.map (fun z => z^k)).sum := by
    rw [← hg]
    simp only [powerSum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X,
      Multiset.map_map]
    rfl
  exact hpf.symm.trans (heq.trans hpg)

/-- Every polynomial of degree below `m` has the same root-multiset sum
over the two sparse factors. Splitting is explicit; this is not yet an
identity for the continuous candidate's moments. -/
theorem low_root_polynomial_eval_equal (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hplus : (plusPoly m κ).Splits) (hminus : (minusPoly m κ).Splits)
    (p : Polynomial ℂ) (hp : p.natDegree < m) :
    ((plusPoly m κ).roots.map p.eval).sum =
      ((minusPoly m κ).roots.map p.eval).sum := by
  have hcard : (plusPoly m κ).roots.card = (minusPoly m κ).roots.card := by
    rw [← hplus.natDegree_eq_card_roots, ← hminus.natDegree_eq_card_roots,
      (plus_monic_degree m κ hm).natDegree_eq,
      (minus_monic_degree m κ hm).natDegree_eq]
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Multiset.sum_map_sum, Multiset.sum_map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]
  congr 1
  by_cases hzero : k = 0
  · simp [hzero, hcard]
  · exact low_root_powers_equal m κ hm hplus hminus k (by omega)
      (by have h := Finset.mem_range.mp hk; omega)

end TwelveSeats.MomentSparseRootPowers
end

-- Source: MomentSparseRootReciprocal.lean

/-! Reciprocal-root symmetry for the sparse threshold factors. This bridges
low power sums toward Laurent expressions; no continuous integral is claimed. -/
noncomputable section
namespace TwelveSeats.MomentSparseRootReciprocal
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentSparseRootPowers
  TwelveSeats.MomentSparseRootCircle

private theorem inverse_roots_of_real_on_circle (p : Polynomial ℂ)
    (hsplit : p.Splits) (hp : p ≠ 0)
    (hreal : p.map (starRingEnd ℂ) = p)
    (hcircle : ∀ z, p.IsRoot z → Complex.normSq z = 1) :
    p.roots.map (fun z => z⁻¹) = p.roots := by
  have hstarInj : Function.Injective (starRingEnd ℂ) := by
    intro a b hab
    have h := congrArg (starRingEnd ℂ) hab
    simpa using h
  have hstar : p.roots.map (starRingEnd ℂ) = p.roots := by
    have h := hsplit.roots_map_of_injective (i := starRingEnd ℂ) hstarInj
    rw [hreal] at h
    exact h.symm
  calc
    p.roots.map (fun z => z⁻¹) = p.roots.map (starRingEnd ℂ) := by
      apply Multiset.map_congr rfl
      intro z hz
      have hr := hcircle z ((Polynomial.mem_roots hp).mp hz)
      apply inv_eq_of_mul_eq_one_right
      rw [Complex.mul_conj, hr]
      norm_num
    _ = p.roots := hstar

theorem plus_inverse_roots (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hsplit : (plusPoly m (κ : ℂ)).Splits) :
    (plusPoly m (κ : ℂ)).roots.map (fun z => z⁻¹) =
      (plusPoly m (κ : ℂ)).roots := by
  apply inverse_roots_of_real_on_circle _ hsplit
    (plus_monic_degree m (κ : ℂ) hm).monic.ne_zero
  · simp [plusPoly]
  · intro z hz
    exact plus_root_on_circle_sq m κ z hκ hz

theorem minus_inverse_roots (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hsplit : (minusPoly m (κ : ℂ)).Splits) :
    (minusPoly m (κ : ℂ)).roots.map (fun z => z⁻¹) =
      (minusPoly m (κ : ℂ)).roots := by
  apply inverse_roots_of_real_on_circle _ hsplit
    (minus_monic_degree m (κ : ℂ) hm).monic.ne_zero
  · simp [minusPoly]
  · intro z hz
    exact minus_root_on_circle_sq m κ z hκ hz

theorem inverse_power_sums_equal (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ : ℂ)).Splits) (hn : (minusPoly m (κ : ℂ)).Splits)
    (k : ℕ) (hk : 0 < k) (hkB : k ≤ m-1) :
    ((plusPoly m (κ : ℂ)).roots.map (fun z => (z⁻¹)^k)).sum =
      ((minusPoly m (κ : ℂ)).roots.map (fun z => (z⁻¹)^k)).sum := by
  have hplus := plus_inverse_roots m κ hm hκ hp
  have hminus := minus_inverse_roots m κ hm hκ hn
  calc
    _ = (((plusPoly m (κ : ℂ)).roots.map (fun z => z⁻¹)).map (fun z => z^k)).sum := by
      rw [Multiset.map_map]
      rfl
    _ = ((plusPoly m (κ : ℂ)).roots.map (fun z => z^k)).sum := by rw [hplus]
    _ = ((minusPoly m (κ : ℂ)).roots.map (fun z => z^k)).sum :=
      low_root_powers_equal m (κ : ℂ) hm hp hn k hk hkB
    _ = (((minusPoly m (κ : ℂ)).roots.map (fun z => z⁻¹)).map (fun z => z^k)).sum := by
      rw [hminus]
    _ = _ := by
      rw [Multiset.map_map]
      rfl

/-- Equal Laurent monomial sums for all exponents of magnitude below `m`. -/
theorem laurent_power_sums_equal (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ : ℂ)).Splits) (hn : (minusPoly m (κ : ℂ)).Splits)
    (e : ℤ) (he : e.natAbs ≤ m-1) :
    ((plusPoly m (κ : ℂ)).roots.map (fun z => z^e)).sum =
      ((minusPoly m (κ : ℂ)).roots.map (fun z => z^e)).sum := by
  cases e with
  | ofNat k =>
    by_cases hk : k = 0
    · subst k
      have hcard : (plusPoly m (κ : ℂ)).roots.card =
          (minusPoly m (κ : ℂ)).roots.card := by
        rw [← hp.natDegree_eq_card_roots, ← hn.natDegree_eq_card_roots,
          (plus_monic_degree m (κ : ℂ) hm).natDegree_eq,
          (minus_monic_degree m (κ : ℂ) hm).natDegree_eq]
      simp [hcard]
    · have hbound : k ≤ m-1 := by simpa using he
      simpa using low_root_powers_equal m (κ : ℂ) hm hp hn k (by omega) hbound
  | negSucc k =>
    have hbound : k+1 ≤ m-1 := by simpa using he
    simpa [zpow_negSucc, ← inv_pow] using
      inverse_power_sums_equal m κ hm hκ hp hn (k+1) (by omega) hbound

/-- Equal mixed positive/negative power sums, the terms in the binomial
expansion of the Joukowski-coordinate powers. -/
theorem mixed_power_sums_equal (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ : ℂ)).Splits) (hn : (minusPoly m (κ : ℂ)).Splits)
    (i j : ℕ) (hi : i ≤ m-1) (hj : j ≤ m-1) :
    ((plusPoly m (κ : ℂ)).roots.map (fun z => z^i * (z⁻¹)^j)).sum =
      ((minusPoly m (κ : ℂ)).roots.map (fun z => z^i * (z⁻¹)^j)).sum := by
  let e : ℤ := (i : ℤ) - (j : ℤ)
  have he : e.natAbs ≤ m-1 := by
    have hi' : (i : ℤ) ≤ (m-1 : ℕ) := by exact_mod_cast hi
    have hj' : (j : ℤ) ≤ (m-1 : ℕ) := by exact_mod_cast hj
    have habs : |e| ≤ ((m-1 : ℕ) : ℤ) := abs_le.mpr
      ⟨by dsimp [e]; omega, by dsimp [e]; omega⟩
    rw [← Int.natCast_natAbs] at habs
    exact_mod_cast habs
  have hpne := (plus_monic_degree m (κ : ℂ) hm).monic.ne_zero
  have hnne := (minus_monic_degree m (κ : ℂ) hm).monic.ne_zero
  have hpmap : (plusPoly m (κ : ℂ)).roots.map (fun z => z^i * (z⁻¹)^j) =
      (plusPoly m (κ : ℂ)).roots.map (fun z => z^e) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := plus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hpne).mp hz)
    have hz0 : z ≠ 0 := by
      intro hz0
      subst z
      norm_num at hc
    dsimp [e]
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have hnmap : (minusPoly m (κ : ℂ)).roots.map (fun z => z^i * (z⁻¹)^j) =
      (minusPoly m (κ : ℂ)).roots.map (fun z => z^e) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := minus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hnne).mp hz)
    have hz0 : z ≠ 0 := by
      intro hz0
      subst z
      norm_num at hc
    dsimp [e]
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hpmap, hnmap]
  exact laurent_power_sums_equal m κ hm hκ hp hn e he

/-- Power sums remain equal after the Joukowski map on nonzero roots. -/
theorem joukowski_power_sums_equal (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ : ℂ)).Splits) (hn : (minusPoly m (κ : ℂ)).Splits)
    (k : ℕ) (hk : k ≤ m-1) :
    ((plusPoly m (κ : ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^k)).sum =
      ((minusPoly m (κ : ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^k)).sum := by
  have hunscaled :
      ((plusPoly m (κ : ℂ)).roots.map (fun z => (z+z⁻¹)^k)).sum =
        ((minusPoly m (κ : ℂ)).roots.map (fun z => (z+z⁻¹)^k)).sum := by
    simp_rw [add_pow]
    rw [Multiset.sum_map_sum, Multiset.sum_map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right]
    congr 1
    apply mixed_power_sums_equal m κ hm hκ hp hn i (k-i)
    · have h := Finset.mem_range.mp hi
      omega
    · omega
  simp_rw [div_pow, div_eq_mul_inv]
  rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, hunscaled]

end TwelveSeats.MomentSparseRootReciprocal
end

-- Source: MomentRealRootSums.lean

/-! Equality of the real-part power sums of the two sparse factor root
multisets. Endpoint and integral identification remain separate. -/
noncomputable section
namespace TwelveSeats.MomentRealRootSums
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentSparseRootCircle
  TwelveSeats.MomentSparseRootReciprocal TwelveSeats.MomentJoukowskiChebyshev
  TwelveSeats.MomentJoukowskiRealRoots

theorem real_part_power_sums_equal (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ : ℂ)).Splits) (hn : (minusPoly m (κ : ℂ)).Splits)
    (k : ℕ) (hk : k ≤ m-1) :
    ((plusPoly m (κ : ℂ)).roots.map (fun z => z.re^k)).sum =
      ((minusPoly m (κ : ℂ)).roots.map (fun z => z.re^k)).sum := by
  have hpne := (plus_monic_degree m (κ : ℂ) hm).monic.ne_zero
  have hnne := (minus_monic_degree m (κ : ℂ) hm).monic.ne_zero
  have hpmap : (plusPoly m (κ : ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^k) =
      (plusPoly m (κ : ℂ)).roots.map (fun z => ((z.re^k : ℝ) : ℂ)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := plus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hpne).mp hz)
    change (joukowski z)^k = _
    rw [joukowski_eq_real_part z hc]
    push_cast
    rfl
  have hnmap : (minusPoly m (κ : ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^k) =
      (minusPoly m (κ : ℂ)).roots.map (fun z => ((z.re^k : ℝ) : ℂ)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := minus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hnne).mp hz)
    change (joukowski z)^k = _
    rw [joukowski_eq_real_part z hc]
    push_cast
    rfl
  have h := joukowski_power_sums_equal m κ hm hκ hp hn k hk
  rw [hpmap, hnmap] at h
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = Complex.ofRealHom _
  rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  exact h

end TwelveSeats.MomentRealRootSums
end

-- Source: MomentUnconditionalRootSums.lean

/-! Constructive root counting closes the complex splitting hypothesis for
0 ≤ κ < 1. The continuous-moment identity is not asserted by this file. -/
noncomputable section
namespace TwelveSeats.MomentUnconditionalRootSums
open TwelveSeats.MomentSelectedMeshRoots TwelveSeats.MomentProductSplit
  TwelveSeats.MomentRealRootSums TwelveSeats.MomentSparseRootCoeffs

theorem product_splits_with_simple_roots (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (productPoly m κ).Splits ∧ (productPoly m κ).roots.Nodup := by
  apply sparse_product_split_simple m κ hm
  intro j
  exact selected_upper_root m κ hm hκ0 hκ1 j

theorem factors_split (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (plusPoly m (κ:ℂ)).Splits ∧ (minusPoly m (κ:ℂ)).Splits := by
  apply both_sparse_factors_split m κ hm
  intro j
  exact selected_upper_root m κ hm hκ0 hκ1 j

theorem real_part_power_sums_equal (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (k : ℕ) (hk : k ≤ m-1) :
    ((plusPoly m (κ:ℂ)).roots.map (fun z => z.re^k)).sum =
      ((minusPoly m (κ:ℂ)).roots.map (fun z => z.re^k)).sum := by
  have hκ2 : κ^2 < 1 := by nlinarith
  obtain ⟨hp, hn⟩ := factors_split m κ hm hκ0 hκ1
  exact TwelveSeats.MomentRealRootSums.real_part_power_sums_equal m κ hm hκ2 hp hn k hk

end TwelveSeats.MomentUnconditionalRootSums
end

-- Source: MomentWeightedRootSum.lean

/-! Equality of low root power sums, expressed as one signed sum over the
simple roots of the product. The sign distinguishes the two factors. -/
noncomputable section
namespace TwelveSeats.MomentWeightedRootSum
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentProductSplit
  TwelveSeats.MomentUnconditionalRootSums

def signedRootPower (m : ℕ) (κ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  if (plusPoly m (κ:ℂ)).IsRoot z then z.re^k else -z.re^k

theorem signed_root_power_sum_zero (m : ℕ) (κ : ℝ) (k : ℕ)
    (hm : 2 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hk : k ≤ m-1) :
    (((productPoly m κ).roots.map (signedRootPower m κ k)).sum) = 0 := by
  classical
  let p := plusPoly m (κ:ℂ)
  let q := minusPoly m (κ:ℂ)
  have hp : p ≠ 0 := (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hq : q ≠ 0 := (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hn := (product_splits_with_simple_roots m κ hm hκ0 hκ1).2
  have hproduct : productPoly m κ = p*q := rfl
  rw [hproduct, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.nodup_add] at hn
  have hdisjoint : ∀ {z : ℂ}, z ∈ p.roots → z ∉ q.roots :=
    Multiset.disjoint_left.mp hn.2.2
  have hplus : p.roots.map (signedRootPower m κ k) = p.roots.map (fun z => z.re^k) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hroot : p.IsRoot z := (Polynomial.mem_roots hp).mp hz
    change (if p.IsRoot z then z.re^k else -(z.re^k)) = z.re^k
    rw [if_pos hroot]
  have hminus : q.roots.map (signedRootPower m κ k) = q.roots.map (fun z => -(z.re^k)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hnot : ¬ p.IsRoot z := by
      intro hroot
      exact (hdisjoint ((Polynomial.mem_roots hp).mpr hroot)) hz
    change (if p.IsRoot z then z.re^k else -(z.re^k)) = -(z.re^k)
    rw [if_neg hnot]
  have heq := real_part_power_sums_equal m κ hm hκ0 hκ1 k hk
  change (p.roots.map (fun z => z.re^k)).sum = (q.roots.map (fun z => z.re^k)).sum at heq
  rw [hproduct, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add,
    Multiset.sum_add, hplus, hminus, Multiset.sum_map_neg, heq]
  ring

end TwelveSeats.MomentWeightedRootSum
end

-- Source: MomentFactorSigns.lean

/-! Determine the sign assigned to each simple product root: cell parity for
nonreal roots and the precise endpoint contributions. -/
noncomputable section
namespace TwelveSeats.MomentFactorSigns
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentProductSplit
  TwelveSeats.MomentRootMesh TwelveSeats.MomentWeightedRootSum
  TwelveSeats.MomentCosineCells

theorem plus_root_iff_even_cell (m j : ℕ) (κ : ℝ) (z : ℂ)
    (hm : 2 ≤ m) (hj : j < m) (hκ : κ^2 < 1) (him : 0 < z.im)
    (hcell : z.re ∈ Set.uIoo (partitionPoint m j) (partitionPoint m (j+1)))
    (hprod : (productPoly m κ).IsRoot z) :
    (plusPoly m (κ:ℂ)).IsRoot z ↔ (-1:ℝ)^j = 1 := by
  have hone : z ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hneg : z ≠ -1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  constructor
  · exact fun hp => plus_root_has_even_cell m j κ z hm hj hκ hone hneg hp hcell
  · intro heven
    have hpq := hprod
    rw [Polynomial.IsRoot.def, productPoly, Polynomial.eval_mul] at hpq
    rcases mul_eq_zero.mp hpq with hp | hq
    · exact hp
    · have hqroot : (minusPoly m (κ:ℂ)).IsRoot z := hq
      have hodd := minus_root_has_odd_cell m j κ z hm hj hκ hone hneg hqroot hcell
      rw [heven] at hodd
      norm_num at hodd

theorem signed_root_power_conj (m : ℕ) (κ : ℝ) (k : ℕ) (z : ℂ) :
    signedRootPower m κ k ((starRingEnd ℂ) z) = signedRootPower m κ k z := by
  have hpmap : (plusPoly m (κ:ℂ)).map (starRingEnd ℂ) = plusPoly m (κ:ℂ) := by
    simp [plusPoly]
  have hroot : (plusPoly m (κ:ℂ)).IsRoot ((starRingEnd ℂ) z) ↔
      (plusPoly m (κ:ℂ)).IsRoot z := by
    constructor
    · intro h
      have h' := h.map (f := starRingEnd ℂ)
      simpa [hpmap] using h'
    · intro h
      have h' := h.map (f := starRingEnd ℂ)
      simpa [hpmap] using h'
  simp only [signedRootPower, hroot, Complex.conj_re]

theorem signed_root_power_one (m : ℕ) (κ : ℝ) (k : ℕ) (hκ0 : 0 ≤ κ) :
    signedRootPower m κ k 1 = -1 := by
  have hnot : ¬ (plusPoly m (κ:ℂ)).IsRoot 1 := by
    intro h
    rw [Polynomial.IsRoot.def, plus_eval] at h
    have hreal := congrArg Complex.re h
    simp at hreal
    linarith
  change (if (plusPoly m (κ:ℂ)).IsRoot 1 then (1:ℝ)^k else -((1:ℝ)^k)) = -1
  rw [if_neg hnot]
  norm_num

theorem signed_root_power_neg_one (m : ℕ) (κ : ℝ) (k : ℕ) (hκ1 : κ < 1) :
    signedRootPower m κ k (-1) = (-1:ℝ)^(m+k) := by
  rcases neg_one_pow_eq_or ℝ m with heven | hodd
  · have hc : (-1:ℂ)^m = 1 := by exact_mod_cast heven
    have hp : (plusPoly m (κ:ℂ)).IsRoot (-1) := by
      rw [Polynomial.IsRoot.def, plus_eval, hc]
      ring
    change (if (plusPoly m (κ:ℂ)).IsRoot (-1) then (-1:ℝ)^k else -((-1:ℝ)^k)) = _
    rw [if_pos hp, pow_add, heven, one_mul]
  · have hc : (-1:ℂ)^m = -1 := by exact_mod_cast hodd
    have hnot : ¬ (plusPoly m (κ:ℂ)).IsRoot (-1) := by
      intro h
      rw [Polynomial.IsRoot.def, plus_eval, hc] at h
      have hval : ((2*(1-κ):ℝ):ℂ) = 0 := by
        push_cast
        linear_combination h
      have hvalR : 2*(1-κ) = 0 := by exact_mod_cast hval
      linarith
    change (if (plusPoly m (κ:ℂ)).IsRoot (-1) then (-1:ℝ)^k else -((-1:ℝ)^k)) = _
    rw [if_neg hnot, pow_add, hodd, neg_one_mul]

end TwelveSeats.MomentFactorSigns
end

-- Source: MomentAlternatingRootSum.lean

/-! Translate the low root-sum identity into the alternating sum of one
crossing per mesh cell. This is an algebraic precursor to the moment integral. -/
noncomputable section
namespace TwelveSeats.MomentAlternatingRootSum
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentProductSplit
  TwelveSeats.MomentWeightedRootSum TwelveSeats.MomentFactorSigns
  TwelveSeats.MomentCosineCells

theorem alternating_crossing_identity (m : ℕ) (κ : ℝ) (k : ℕ)
    (hm : 2 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hk : k ≤ m-1)
    (upper : Fin m → ℂ)
    (hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) :
    2*(∑ j : Fin m, (-1:ℝ)^j.val * (upper j).re^k) + (-1:ℝ)^(m+k) - 1 = 0 := by
  classical
  have hκ2 : κ^2 < 1 := by nlinarith
  obtain ⟨all, hsides, hends, hroots⟩ := supplied_upper_roots_enumerate m κ hm upper hs
  have hsum := signed_root_power_sum_zero m κ k hm hκ0 hκ1 hk
  rw [hroots, Multiset.map_map] at hsum
  change (∑ a : (Fin m × Bool) ⊕ Bool, signedRootPower m κ k (all a)) = 0 at hsum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum
  have hpair (j : Fin m) :
      (∑ b : Bool, signedRootPower m κ k (all (.inl (j,b)))) =
        2*((-1:ℝ)^j.val * (upper j).re^k) := by
    rw [Fintype.sum_bool, hsides j true, hsides j false]
    simp only [Bool.false_eq_true, if_false, if_true, signed_root_power_conj]
    have hiff := plus_root_iff_even_cell m j.val κ (upper j) hm j.isLt hκ2
      (hs j).2.1 (hs j).1 (hs j).2.2
    rcases neg_one_pow_eq_or ℝ j.val with heven | hodd
    · have hp : (plusPoly m (κ:ℂ)).IsRoot (upper j) := hiff.mpr heven
      change (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^k else -(upper j).re^k) +
        (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^k else -(upper j).re^k) = _
      rw [if_pos hp, heven]
      ring
    · have hnot : ¬ (plusPoly m (κ:ℂ)).IsRoot (upper j) := by
        intro hp
        have h := hiff.mp hp
        rw [hodd] at h
        norm_num at h
      change (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^k else -(upper j).re^k) +
        (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^k else -(upper j).re^k) = _
      rw [if_neg hnot, hodd]
      ring
  have hend : (∑ b : Bool, signedRootPower m κ k (all (.inr b))) = (-1:ℝ)^(m+k)-1 := by
    rw [Fintype.sum_bool, hends true, hends false]
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [signed_root_power_neg_one m κ k hκ1, signed_root_power_one m κ k hκ0]
    ring
  simp_rw [hpair] at hsum
  rw [hend, ← Finset.mul_sum] at hsum
  linarith

theorem alternating_crossing_odd_total (m : ℕ) (κ : ℝ) (k : ℕ)
    (hm : 2 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hk : k ≤ m-1)
    (hodd : (-1:ℝ)^(m+k) = -1) (upper : Fin m → ℂ)
    (hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) :
    (∑ j : Fin m, (-1:ℝ)^j.val * (upper j).re^k) = 1 := by
  have h := alternating_crossing_identity m κ k hm hκ0 hκ1 hk upper hs
  rw [hodd] at h
  linarith

end TwelveSeats.MomentAlternatingRootSum
end

-- Source: MomentHighRootCoeffs.lean

/-! The two sparse factors differ only at coefficients 0 and 1. These
identities prepare Newton's formulas for their first unequal power sums. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentHighRootCoeffs
open Polynomial TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentUnconditionalRootSums

theorem sparse_coefficients (m : ℕ) (κ : ℂ) (hm : 2 ≤ m) :
    (plusPoly m κ).coeff 0 = 1 ∧ (minusPoly m κ).coeff 0 = -1 ∧
    (plusPoly m κ).coeff 1 = κ ∧ (minusPoly m κ).coeff 1 = -κ ∧
    (plusPoly m κ).coeff m = κ ∧ (minusPoly m κ).coeff m = κ := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hsucc0 : m+1 ≠ 0 := by omega
  have hsucc1 : m+1 ≠ 1 := by omega
  have hsuccm : m+1 ≠ m := by omega
  simp [plusPoly, minusPoly, Polynomial.coeff_X_pow, Polynomial.coeff_one,
    Polynomial.coeff_X, hm0, hm1, hsucc0, hsucc1, hsuccm,
    Ne.symm hm0, Ne.symm hm1, Ne.symm hsuccm]

theorem plus_root_esymm_one (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hp : (plusPoly m κ).Splits) : (plusPoly m κ).roots.esymm 1 = -κ := by
  have hdegree := plus_monic_degree m κ hm
  have h := Polynomial.coeff_eq_esymm_roots_of_splits hp
    (show m ≤ (plusPoly m κ).natDegree by rw [hdegree.natDegree_eq]; omega)
  have hcoeff := (sparse_coefficients m κ hm).2.2.2.2.1
  rw [hdegree.natDegree_eq, hdegree.leadingCoeff_eq] at h
  simp only [Nat.add_sub_cancel_left, pow_one, one_mul, neg_mul] at h
  rw [hcoeff] at h
  linear_combination h

theorem minus_root_esymm_one (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hp : (minusPoly m κ).Splits) : (minusPoly m κ).roots.esymm 1 = -κ := by
  have hdegree := minus_monic_degree m κ hm
  have h := Polynomial.coeff_eq_esymm_roots_of_splits hp
    (show m ≤ (minusPoly m κ).natDegree by rw [hdegree.natDegree_eq]; omega)
  have hcoeff := (sparse_coefficients m κ hm).2.2.2.2.2
  rw [hdegree.natDegree_eq, hdegree.leadingCoeff_eq] at h
  simp only [Nat.add_sub_cancel_left, pow_one, one_mul, neg_mul] at h
  rw [hcoeff] at h
  linear_combination h

theorem root_esymm_difference_m (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hp : (plusPoly m κ).Splits) (hn : (minusPoly m κ).Splits) :
    (-1:ℂ)^m * ((plusPoly m κ).roots.esymm m - (minusPoly m κ).roots.esymm m) = 2*κ := by
  have hpd := plus_monic_degree m κ hm
  have hnd := minus_monic_degree m κ hm
  have hpv := Polynomial.coeff_eq_esymm_roots_of_splits hp
    (show 1 ≤ (plusPoly m κ).natDegree by rw [hpd.natDegree_eq]; omega)
  have hnv := Polynomial.coeff_eq_esymm_roots_of_splits hn
    (show 1 ≤ (minusPoly m κ).natDegree by rw [hnd.natDegree_eq]; omega)
  have ⟨_, _, hc1, hc2, _, _⟩ := sparse_coefficients m κ hm
  rw [hpd.natDegree_eq, hpd.leadingCoeff_eq] at hpv
  rw [hnd.natDegree_eq, hnd.leadingCoeff_eq] at hnv
  simp only [Nat.add_sub_cancel, one_mul] at hpv hnv
  rw [hc1] at hpv
  rw [hc2] at hnv
  linear_combination -hpv + hnv

theorem root_esymm_difference_succ (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hp : (plusPoly m κ).Splits) (hn : (minusPoly m κ).Splits) :
    (-1:ℂ)^(m+1) * ((plusPoly m κ).roots.esymm (m+1) -
      (minusPoly m κ).roots.esymm (m+1)) = 2 := by
  have hpd := plus_monic_degree m κ hm
  have hnd := minus_monic_degree m κ hm
  have hpv := Polynomial.coeff_eq_esymm_roots_of_splits hp
    (show 0 ≤ (plusPoly m κ).natDegree by omega)
  have hnv := Polynomial.coeff_eq_esymm_roots_of_splits hn
    (show 0 ≤ (minusPoly m κ).natDegree by omega)
  have ⟨hc1, hc2, _, _, _, _⟩ := sparse_coefficients m κ hm
  rw [hpd.natDegree_eq, hpd.leadingCoeff_eq] at hpv
  rw [hnd.natDegree_eq, hnd.leadingCoeff_eq] at hnv
  simp only [Nat.sub_zero, one_mul] at hpv hnv
  rw [hc1] at hpv
  rw [hc2] at hnv
  linear_combination -hpv + hnv

end TwelveSeats.MomentHighRootCoeffs
end

-- Source: MomentNewtonFirstGap.lean

/-! The first unequal power sum of two root multisets whose elementary
symmetric functions agree below degree m. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentNewtonFirstGap
open scoped BigOperators
open TwelveSeats.MomentSparseRootPowers
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem newton (f : σ → ℂ) (k : ℕ) (hk : 0 < k) :
    powerSum f k = (-1)^(k+1) * k * elementary f k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1)^a.1 * elementary f a.1 * powerSum f a.2 := by
  have h := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum σ ℂ k hk)
  simpa only [powerSum, elementary, map_sub, map_mul, map_pow, map_sum,
    map_neg, map_one, map_natCast] using h

theorem first_gap (f : σ → ℂ) (g : τ → ℂ) (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (he : ∀ i ≤ m-1, elementary f i = elementary g i)
    (hdiff : (-1:ℂ)^m * (elementary f m - elementary g m) = 2*κ) :
    powerSum f m - powerSum g m = -2*(m:ℂ)*κ := by
  have hlow := low_powers_equal f g (m-1) he
  have hsum :
      (∑ a ∈ Finset.antidiagonal m with a.1 ∈ Set.Ioo 0 m,
        (-1:ℂ)^a.1 * elementary f a.1 * powerSum f a.2) =
      ∑ a ∈ Finset.antidiagonal m with a.1 ∈ Set.Ioo 0 m,
        (-1:ℂ)^a.1 * elementary g a.1 * powerSum g a.2 := by
    apply Finset.sum_congr rfl
    intro a ha
    have hfilter := Finset.mem_filter.mp ha
    have hdiag := Finset.mem_antidiagonal.mp hfilter.1
    have hlo : 0 < a.1 := hfilter.2.1
    have hhi : a.1 < m := hfilter.2.2
    rw [he a.1 (by omega), hlow a.2 (by omega) (by omega)]
  calc
    _ = -(m:ℂ)*((-1:ℂ)^m * (elementary f m - elementary g m)) := by
      rw [newton f m (by omega), newton g m (by omega), hsum, pow_succ]
      ring
    _ = _ := by rw [hdiff]; ring

end TwelveSeats.MomentNewtonFirstGap
end

-- Source: MomentNewtonSecondGap.lean

/-! The next power-sum difference, retaining both boundary terms in Newton's
identity. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentNewtonSecondGap
open scoped BigOperators
open TwelveSeats.MomentSparseRootPowers TwelveSeats.MomentNewtonFirstGap
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem powerSum_one (f : σ → ℂ) : powerSum f 1 = elementary f 1 := by
  simp only [powerSum, elementary, MvPolynomial.psum_one, MvPolynomial.esymm_one]

theorem second_gap (f : σ → ℂ) (g : τ → ℂ) (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (he : ∀ i ≤ m-1, elementary f i = elementary g i)
    (he1 : elementary f 1 = -κ)
    (hdiffm : (-1:ℂ)^m * (elementary f m - elementary g m) = 2*κ)
    (hdiffn : (-1:ℂ)^(m+1) * (elementary f (m+1) - elementary g (m+1)) = 2) :
    powerSum f (m+1) - powerSum g (m+1) = -2*((m:ℂ)+1)*(1-κ^2) := by
  classical
  have heg1 : elementary g 1 = -κ := (he 1 (by omega)).symm.trans he1
  have hpf1 : powerSum f 1 = -κ := (powerSum_one f).trans he1
  have hpg1 : powerSum g 1 = -κ := (powerSum_one g).trans heg1
  have hfirst := first_gap f g m κ hm he hdiffm
  have hlow := low_powers_equal f g (m-1) he
  let I : Finset (ℕ × ℕ) := (Finset.antidiagonal (m+1)).filter (fun a => a.1 ∈ Set.Ioo 0 (m+1))
  let J : Finset (ℕ × ℕ) := {(1,m),(m,1)}
  let term : ℕ × ℕ → ℂ := fun a => (-1:ℂ)^a.1 *
    (elementary f a.1 * powerSum f a.2 - elementary g a.1 * powerSum g a.2)
  have hsub : J ⊆ I := by
    intro a ha
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;>
      simp [I, Finset.mem_antidiagonal, Set.mem_Ioo] <;> omega
  have hsum : (∑ a ∈ Finset.antidiagonal (m+1) with a.1 ∈ Set.Ioo 0 (m+1),
        (-1:ℂ)^a.1 * elementary f a.1 * powerSum f a.2) -
      (∑ a ∈ Finset.antidiagonal (m+1) with a.1 ∈ Set.Ioo 0 (m+1),
        (-1:ℂ)^a.1 * elementary g a.1 * powerSum g a.2) =
      -2*((m:ℂ)+1)*κ^2 := by
    rw [← Finset.sum_sub_distrib]
    change (∑ a ∈ I, ((-1:ℂ)^a.1 * elementary f a.1 * powerSum f a.2 -
      (-1:ℂ)^a.1 * elementary g a.1 * powerSum g a.2)) = _
    have hterm : (∑ a ∈ I, ((-1:ℂ)^a.1 * elementary f a.1 * powerSum f a.2 -
        (-1:ℂ)^a.1 * elementary g a.1 * powerSum g a.2)) = ∑ a ∈ I, term a := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [term]
      ring
    rw [hterm, ← Finset.sum_subset hsub (f := term) (by
      intro a ha hnot
      have hd := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have hlo := (Finset.mem_filter.mp ha).2.1
      have hhi := (Finset.mem_filter.mp ha).2.2
      have hne1 : a.1 ≠ 1 := by
        intro hh
        apply hnot
        have ha2 : a.2 = m := by omega
        simp [J, Prod.ext_iff, hh, ha2]
      have hnem : a.1 ≠ m := by
        intro hh
        apply hnot
        have ha2 : a.2 = 1 := by omega
        simp [J, Prod.ext_iff, hh, ha2]
      dsimp [term]
      rw [he a.1 (by omega), hlow a.2 (by omega) (by omega)]
      ring)]
    have hne : (1,m) ≠ (m,1) := by intro h; have := congrArg Prod.fst h; omega
    have hnotin : (1,m) ∉ ({(m,1)} : Finset (ℕ × ℕ)) := by
      simpa only [Finset.mem_singleton] using hne
    change (∑ a ∈ ({(1,m),(m,1)} : Finset (ℕ × ℕ)), term a) = _
    rw [Finset.sum_insert hnotin, Finset.sum_singleton]
    calc
      _ = κ*(powerSum f m - powerSum g m) -
          κ*((-1:ℂ)^m * (elementary f m - elementary g m)) := by
        simp [term, he1, heg1, hpf1, hpg1]
        ring
      _ = _ := by rw [hfirst, hdiffm]; push_cast; ring
  calc
    _ = -((m:ℂ)+1)*((-1:ℂ)^(m+1) *
          (elementary f (m+1) - elementary g (m+1))) -
          ((∑ a ∈ Finset.antidiagonal (m+1) with a.1 ∈ Set.Ioo 0 (m+1),
            (-1:ℂ)^a.1 * elementary f a.1 * powerSum f a.2) -
           (∑ a ∈ Finset.antidiagonal (m+1) with a.1 ∈ Set.Ioo 0 (m+1),
            (-1:ℂ)^a.1 * elementary g a.1 * powerSum g a.2)) := by
      rw [TwelveSeats.MomentNewtonFirstGap.newton f (m+1) (by omega),
        TwelveSeats.MomentNewtonFirstGap.newton g (m+1) (by omega), pow_succ]
      push_cast
      ring
    _ = _ := by rw [hdiffn, hsum]; ring

end TwelveSeats.MomentNewtonSecondGap
end

-- Source: MomentHighRootPowers.lean

/-! Exact (m+1)-st root-power-sum difference of the sparse factors. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentHighRootPowers
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentSparseRootPowers
  TwelveSeats.MomentHighRootCoeffs TwelveSeats.MomentNewtonSecondGap

theorem high_root_power_sum_difference (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hp : (plusPoly m κ).Splits) (hn : (minusPoly m κ).Splits) :
    ((plusPoly m κ).roots.map (fun z => z^(m+1))).sum -
      ((minusPoly m κ).roots.map (fun z => z^(m+1))).sum =
      -2*((m:ℂ)+1)*(1-κ^2) := by
  let L := (plusPoly m κ).roots.toList
  let R := (minusPoly m κ).roots.toList
  let f : Fin L.length → ℂ := L.get
  let g : Fin R.length → ℂ := R.get
  have hf : Finset.univ.val.map f = (plusPoly m κ).roots := by
    rw [Fin.univ_val_map]
    change (List.ofFn L.get : Multiset ℂ) = _
    rw [List.ofFn_get]
    exact Multiset.coe_toList _
  have hg : Finset.univ.val.map g = (minusPoly m κ).roots := by
    rw [Fin.univ_val_map]
    change (List.ofFn R.get : Multiset ℂ) = _
    rw [List.ofFn_get]
    exact Multiset.coe_toList _
  have hef (i : ℕ) : elementary f i = (plusPoly m κ).roots.esymm i := by
    rw [elementary, MvPolynomial.aeval_esymm_eq_multiset_esymm, hf]
  have heg (i : ℕ) : elementary g i = (minusPoly m κ).roots.esymm i := by
    rw [elementary, MvPolynomial.aeval_esymm_eq_multiset_esymm, hg]
  have he : ∀ i ≤ m-1, elementary f i = elementary g i := by
    intro i hi
    rw [hef, heg]
    exact low_root_esymm_equal m κ hm hp hn i hi
  have he1 : elementary f 1 = -κ := by
    rw [hef]
    exact plus_root_esymm_one m κ hm hp
  have hdm : (-1:ℂ)^m * (elementary f m - elementary g m) = 2*κ := by
    rw [hef, heg]
    exact root_esymm_difference_m m κ hm hp hn
  have hdn : (-1:ℂ)^(m+1) * (elementary f (m+1) - elementary g (m+1)) = 2 := by
    rw [hef, heg]
    exact root_esymm_difference_succ m κ hm hp hn
  have hpf : powerSum f (m+1) = ((plusPoly m κ).roots.map (fun z => z^(m+1))).sum := by
    rw [← hf]
    simp only [powerSum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X,
      Multiset.map_map]
    rfl
  have hpg : powerSum g (m+1) = ((minusPoly m κ).roots.map (fun z => z^(m+1))).sum := by
    rw [← hg]
    simp only [powerSum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X,
      Multiset.map_map]
    rfl
  have h := second_gap f g m κ hm he he1 hdm hdn
  rwa [hpf, hpg] at h

end TwelveSeats.MomentHighRootPowers
end

-- Source: MomentMixedLaurentGap.lean

/-! Laurent exponents are controlled by their difference, even when an
individual binomial exponent reaches m. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentMixedLaurentGap
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentSparseRootCircle
  TwelveSeats.MomentSparseRootReciprocal TwelveSeats.MomentHighRootPowers

theorem mixed_sums_equal_of_exponent_bound (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ:ℂ)).Splits) (hn : (minusPoly m (κ:ℂ)).Splits)
    (i j : ℕ) (he : ((i:ℤ)-(j:ℤ)).natAbs ≤ m-1) :
    ((plusPoly m (κ:ℂ)).roots.map (fun z => z^i * (z⁻¹)^j)).sum =
      ((minusPoly m (κ:ℂ)).roots.map (fun z => z^i * (z⁻¹)^j)).sum := by
  let e : ℤ := (i:ℤ)-(j:ℤ)
  have hpne := (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hnne := (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hpmap : (plusPoly m (κ:ℂ)).roots.map (fun z => z^i * (z⁻¹)^j) =
      (plusPoly m (κ:ℂ)).roots.map (fun z => z^e) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := plus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hpne).mp hz)
    have hz0 : z ≠ 0 := by intro hz0; subst z; norm_num at hc
    dsimp [e]
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have hnmap : (minusPoly m (κ:ℂ)).roots.map (fun z => z^i * (z⁻¹)^j) =
      (minusPoly m (κ:ℂ)).roots.map (fun z => z^e) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := minus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hnne).mp hz)
    have hz0 : z ≠ 0 := by intro hz0; subst z; norm_num at hc
    dsimp [e]
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hpmap, hnmap]
  exact laurent_power_sums_equal m κ hm hκ hp hn e he

theorem inverse_high_root_sum_difference (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ:ℂ)).Splits) (hn : (minusPoly m (κ:ℂ)).Splits) :
    ((plusPoly m (κ:ℂ)).roots.map (fun z => (z⁻¹)^(m+1))).sum -
      ((minusPoly m (κ:ℂ)).roots.map (fun z => (z⁻¹)^(m+1))).sum =
      -2*((m:ℂ)+1)*(1-(κ:ℂ)^2) := by
  have hplus := plus_inverse_roots m κ hm hκ hp
  have hminus := minus_inverse_roots m κ hm hκ hn
  have hps : ((plusPoly m (κ:ℂ)).roots.map (fun z => (z⁻¹)^(m+1))).sum =
      ((plusPoly m (κ:ℂ)).roots.map (fun z => z^(m+1))).sum := by
    calc
      _ = (((plusPoly m (κ:ℂ)).roots.map (fun z => z⁻¹)).map (fun z => z^(m+1))).sum := by
        rw [Multiset.map_map]
        rfl
      _ = _ := by rw [hplus]
  have hms : ((minusPoly m (κ:ℂ)).roots.map (fun z => (z⁻¹)^(m+1))).sum =
      ((minusPoly m (κ:ℂ)).roots.map (fun z => z^(m+1))).sum := by
    calc
      _ = (((minusPoly m (κ:ℂ)).roots.map (fun z => z⁻¹)).map (fun z => z^(m+1))).sum := by
        rw [Multiset.map_map]
        rfl
      _ = _ := by rw [hminus]
  rw [hps, hms]
  exact high_root_power_sum_difference m (κ:ℂ) hm hp hn

end TwelveSeats.MomentMixedLaurentGap
end

-- Source: MomentJoukowskiHighGap.lean

/-! In the binomial expansion of the high Joukowski power, all interior
Laurent terms cancel; the two endpoint terms give the exact gap. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentJoukowskiHighGap
open scoped BigOperators
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentMixedLaurentGap
  TwelveSeats.MomentHighRootPowers

def mixedSum (p : Polynomial ℂ) (i j : ℕ) : ℂ :=
  (p.roots.map (fun z => z^i * (z⁻¹)^j)).sum

theorem mixed_sum_expansion (p : Polynomial ℂ) (n : ℕ) :
    (p.roots.map (fun z => (z+z⁻¹)^n)).sum =
      ∑ i ∈ Finset.range (n+1), mixedSum p i (n-i) * (n.choose i : ℂ) := by
  simp_rw [add_pow]
  rw [Multiset.sum_map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Multiset.sum_map_mul_right]
  rfl

theorem high_joukowski_difference (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ:ℂ)).Splits) (hn : (minusPoly m (κ:ℂ)).Splits) :
    ((plusPoly m (κ:ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^(m+1))).sum -
      ((minusPoly m (κ:ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^(m+1))).sum =
      -2*((m:ℂ)+1)*(1-(κ:ℂ)^2)/(2:ℂ)^m := by
  let p := plusPoly m (κ:ℂ)
  let n := minusPoly m (κ:ℂ)
  let N := m+1
  let term : ℕ → ℂ := fun i => (mixedSum p i (N-i) - mixedSum n i (N-i)) * (N.choose i : ℂ)
  have hpow := high_root_power_sum_difference m (κ:ℂ) hm hp hn
  have hinv := inverse_high_root_sum_difference m κ hm hκ hp hn
  have hmiddle (i : ℕ) (hi : i ∈ Finset.range (N+1)) (hnot : i ∉ ({0,N} : Finset ℕ)) : term i = 0 := by
    have hib := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro h; apply hnot; simp [h]
    have hiN : i ≠ N := by intro h; apply hnot; simp [h]
    have him : i ≤ m := by dsimp [N] at *; omega
    have hmn : 1 ≤ N-i := by omega
    have heabs : |(i:ℤ)-((N-i:ℕ):ℤ)| ≤ ((m-1:ℕ):ℤ) := by
      apply abs_le.mpr
      constructor <;> dsimp [N] at * <;> omega
    rw [← Int.natCast_natAbs] at heabs
    have he : ((i:ℤ)-((N-i:ℕ):ℤ)).natAbs ≤ m-1 := by exact_mod_cast heabs
    have h := mixed_sums_equal_of_exponent_bound m κ hm hκ hp hn i (N-i) he
    change mixedSum p i (N-i) = mixedSum n i (N-i) at h
    simp [term, h]
  have hsub : ({0,N} : Finset ℕ) ⊆ Finset.range (N+1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  have hunscaled : (p.roots.map (fun z => (z+z⁻¹)^N)).sum -
      (n.roots.map (fun z => (z+z⁻¹)^N)).sum = -4*((m:ℂ)+1)*(1-(κ:ℂ)^2) := by
    rw [mixed_sum_expansion, mixed_sum_expansion, ← Finset.sum_sub_distrib]
    have heq : (∑ i ∈ Finset.range (N+1),
        (mixedSum p i (N-i) * (N.choose i : ℂ) - mixedSum n i (N-i) * (N.choose i : ℂ))) =
        ∑ i ∈ Finset.range (N+1), term i := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [term]
      ring
    rw [heq, ← Finset.sum_subset hsub hmiddle]
    have hN : (0:ℕ) ≠ N := by dsimp [N]; omega
    have hnotin : (0:ℕ) ∉ ({N} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hN
    rw [Finset.sum_insert hnotin, Finset.sum_singleton]
    have h0 : term 0 = -2*((m:ℂ)+1)*(1-(κ:ℂ)^2) := by
      simpa [term, mixedSum, p, n, N] using hinv
    have hNterm : term N = -2*((m:ℂ)+1)*(1-(κ:ℂ)^2) := by
      simpa [term, mixedSum, p, n, N] using hpow
    rw [h0, hNterm]
    ring
  change (p.roots.map (fun z => ((z+z⁻¹)/2)^N)).sum -
      (n.roots.map (fun z => ((z+z⁻¹)/2)^N)).sum = _
  simp_rw [div_pow, div_eq_mul_inv]
  rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, ← sub_mul, hunscaled]
  dsimp [N]
  rw [pow_succ]
  have htwo : (2:ℂ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  <;> ring

end TwelveSeats.MomentJoukowskiHighGap
end

-- Source: MomentRealHighGap.lean

/-! On the unit circle the Joukowski map is the real part, giving the exact
high real-root power-sum difference. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentRealHighGap
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentSparseRootCircle
  TwelveSeats.MomentJoukowskiChebyshev TwelveSeats.MomentJoukowskiRealRoots
  TwelveSeats.MomentJoukowskiHighGap

theorem real_high_root_difference (m : ℕ) (κ : ℝ) (hm : 2 ≤ m) (hκ : κ^2 < 1)
    (hp : (plusPoly m (κ:ℂ)).Splits) (hn : (minusPoly m (κ:ℂ)).Splits) :
    ((plusPoly m (κ:ℂ)).roots.map (fun z => z.re^(m+1))).sum -
      ((minusPoly m (κ:ℂ)).roots.map (fun z => z.re^(m+1))).sum =
      -2*((m:ℝ)+1)*(1-κ^2)/(2:ℝ)^m := by
  have hpne := (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hnne := (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hpmap : (plusPoly m (κ:ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^(m+1)) =
      (plusPoly m (κ:ℂ)).roots.map (fun z => ((z.re^(m+1) : ℝ) : ℂ)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := plus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hpne).mp hz)
    change (joukowski z)^(m+1) = _
    rw [joukowski_eq_real_part z hc]
    push_cast
    rfl
  have hnmap : (minusPoly m (κ:ℂ)).roots.map (fun z => ((z+z⁻¹)/2)^(m+1)) =
      (minusPoly m (κ:ℂ)).roots.map (fun z => ((z.re^(m+1) : ℝ) : ℂ)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hc := minus_root_on_circle_sq m κ z hκ ((Polynomial.mem_roots hnne).mp hz)
    change (joukowski z)^(m+1) = _
    rw [joukowski_eq_real_part z hc]
    push_cast
    rfl
  have h := high_joukowski_difference m κ hm hκ hp hn
  rw [hpmap, hnmap] at h
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = Complex.ofRealHom _
  rw [map_sub, map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  change (Multiset.map (fun z => ((z.re^(m+1) : ℝ) : ℂ)) (plusPoly m (κ:ℂ)).roots).sum -
      (Multiset.map (fun z => ((z.re^(m+1) : ℝ) : ℂ)) (minusPoly m (κ:ℂ)).roots).sum =
      ((-2*((m:ℝ)+1)*(1-κ^2)/(2:ℝ)^m : ℝ) : ℂ)
  push_cast
  push_cast at h
  exact h

end TwelveSeats.MomentRealHighGap
end

-- Source: MomentSignedHighGap.lean

/-! Signed root sums equal the difference between the two sparse factors. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentSignedHighGap
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentProductSplit
  TwelveSeats.MomentUnconditionalRootSums TwelveSeats.MomentWeightedRootSum
  TwelveSeats.MomentRealHighGap

theorem signed_root_power_sum_eq_difference (m : ℕ) (κ : ℝ) (k : ℕ)
    (hm : 2 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (((productPoly m κ).roots.map (signedRootPower m κ k)).sum) =
      ((plusPoly m (κ:ℂ)).roots.map (fun z => z.re^k)).sum -
        ((minusPoly m (κ:ℂ)).roots.map (fun z => z.re^k)).sum := by
  classical
  let p := plusPoly m (κ:ℂ)
  let q := minusPoly m (κ:ℂ)
  have hp : p ≠ 0 := (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hq : q ≠ 0 := (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hn := (product_splits_with_simple_roots m κ hm hκ0 hκ1).2
  have hproduct : productPoly m κ = p*q := rfl
  rw [hproduct, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.nodup_add] at hn
  have hdisjoint : ∀ {z : ℂ}, z ∈ p.roots → z ∉ q.roots :=
    Multiset.disjoint_left.mp hn.2.2
  have hplus : p.roots.map (signedRootPower m κ k) = p.roots.map (fun z => z.re^k) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hroot : p.IsRoot z := (Polynomial.mem_roots hp).mp hz
    change (if p.IsRoot z then z.re^k else -(z.re^k)) = z.re^k
    rw [if_pos hroot]
  have hminus : q.roots.map (signedRootPower m κ k) = q.roots.map (fun z => -(z.re^k)) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hnot : ¬ p.IsRoot z := by
      intro hroot
      exact (hdisjoint ((Polynomial.mem_roots hp).mpr hroot)) hz
    change (if p.IsRoot z then z.re^k else -(z.re^k)) = -(z.re^k)
    rw [if_neg hnot]
  rw [hproduct, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add,
    Multiset.sum_add, hplus, hminus, Multiset.sum_map_neg]
  ring

theorem signed_high_root_sum (m : ℕ) (κ : ℝ)
    (hm : 2 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (((productPoly m κ).roots.map (signedRootPower m κ (m+1))).sum) =
      -2*((m:ℝ)+1)*(1-κ^2)/(2:ℝ)^m := by
  rw [signed_root_power_sum_eq_difference m κ (m+1) hm hκ0 hκ1]
  have hκ2 : κ^2 < 1 := by nlinarith
  obtain ⟨hp, hn⟩ := factors_split m κ hm hκ0 hκ1
  exact real_high_root_difference m κ hm hκ2 hp hn

end TwelveSeats.MomentSignedHighGap
end

-- Source: MomentAlternatingHighGap.lean

/-! Exact high-order alternating sum of the threshold crossings. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentAlternatingHighGap
open scoped BigOperators
open TwelveSeats.MomentSparseRootCoeffs TwelveSeats.MomentProductSplit
  TwelveSeats.MomentWeightedRootSum TwelveSeats.MomentFactorSigns
  TwelveSeats.MomentCosineCells TwelveSeats.MomentSignedHighGap

theorem alternating_crossing_high_identity (m : ℕ) (κ : ℝ)
    (hm : 2 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (upper : Fin m → ℂ)
    (hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) :
    2*(∑ j : Fin m, (-1:ℝ)^j.val * (upper j).re^(m+1)) - 2 =
      -2*((m:ℝ)+1)*(1-κ^2)/(2:ℝ)^m := by
  classical
  have hκ2 : κ^2 < 1 := by nlinarith
  obtain ⟨all, hsides, hends, hroots⟩ := supplied_upper_roots_enumerate m κ hm upper hs
  have hsum := signed_high_root_sum m κ hm hκ0 hκ1
  rw [hroots, Multiset.map_map] at hsum
  change (∑ a : (Fin m × Bool) ⊕ Bool, signedRootPower m κ (m+1) (all a)) = _ at hsum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum
  have hpair (j : Fin m) :
      (∑ b : Bool, signedRootPower m κ (m+1) (all (.inl (j,b)))) =
        2*((-1:ℝ)^j.val * (upper j).re^(m+1)) := by
    rw [Fintype.sum_bool, hsides j true, hsides j false]
    simp only [Bool.false_eq_true, if_false, if_true, signed_root_power_conj]
    have hiff := plus_root_iff_even_cell m j.val κ (upper j) hm j.isLt hκ2
      (hs j).2.1 (hs j).1 (hs j).2.2
    rcases neg_one_pow_eq_or ℝ j.val with heven | hodd
    · have hp : (plusPoly m (κ:ℂ)).IsRoot (upper j) := hiff.mpr heven
      change (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^(m+1) else -(upper j).re^(m+1)) +
        (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^(m+1) else -(upper j).re^(m+1)) = _
      rw [if_pos hp, heven]
      ring
    · have hnot : ¬ (plusPoly m (κ:ℂ)).IsRoot (upper j) := by
        intro hp
        have h := hiff.mp hp
        rw [hodd] at h
        norm_num at h
      change (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^(m+1) else -(upper j).re^(m+1)) +
        (if (plusPoly m (κ:ℂ)).IsRoot (upper j) then (upper j).re^(m+1) else -(upper j).re^(m+1)) = _
      rw [if_neg hnot, hodd]
      ring
  have hend : (∑ b : Bool, signedRootPower m κ (m+1) (all (.inr b))) = -2 := by
    rw [Fintype.sum_bool, hends true, hends false]
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [signed_root_power_neg_one m κ (m+1) hκ1, signed_root_power_one m κ (m+1) hκ0]
    have hodd : (-1:ℝ)^(m+(m+1)) = -1 := by
      have hindex : m+(m+1) = 2*m+1 := by omega
      rw [hindex, pow_add, pow_mul]
      norm_num
    rw [hodd]
    ring
  simp_rw [hpair] at hsum
  rw [hend, ← Finset.mul_sum] at hsum
  linarith

end TwelveSeats.MomentAlternatingHighGap
end

-- Source: MomentRootFirstSum.lean

/-! Vieta's formula for the first real-part sums, without assuming complex
algebraic closure or the missing continuous interval integral. -/
noncomputable section
namespace TwelveSeats.MomentRootFirstSum
open Polynomial TwelveSeats.MomentSparseRootCoeffs
  TwelveSeats.MomentUnconditionalRootSums

private theorem plus_coeff_at_m (m : ℕ) (κ : ℂ) (hm : 2 ≤ m) :
    (plusPoly m κ).coeff m = κ := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≠ m := by omega
  simp [plusPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, hm0, hm1]

private theorem plus_root_sum (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hs : (plusPoly m κ).Splits) : (plusPoly m κ).roots.sum = -κ := by
  have hd := plus_monic_degree m κ hm
  have hn : (plusPoly m κ).nextCoeff = κ := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hd.natDegree_eq]; omega), hd.natDegree_eq]
    simpa using plus_coeff_at_m m κ hm
  have h := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn, hd.leadingCoeff_eq] at h
  linear_combination h

private theorem minus_root_sum (m : ℕ) (κ : ℂ) (hm : 2 ≤ m)
    (hs : (minusPoly m κ).Splits) : (minusPoly m κ).roots.sum = -κ := by
  have hd := minus_monic_degree m κ hm
  have hc : (minusPoly m κ).coeff m = κ := by
    rw [← high_coeff_equal m κ m hm]
    exact plus_coeff_at_m m κ hm
  have hn : (minusPoly m κ).nextCoeff = κ := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hd.natDegree_eq]; omega), hd.natDegree_eq]
    simpa using hc
  have h := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn, hd.leadingCoeff_eq] at h
  linear_combination h

theorem plus_real_part_sum (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ((plusPoly m (κ:ℂ)).roots.map Complex.re).sum = -κ := by
  have hs := (factors_split m κ hm hκ0 hκ1).1
  have h := congrArg Complex.re (plus_root_sum m (κ:ℂ) hm hs)
  have heq := map_multiset_sum Complex.reAddGroupHom ((plusPoly m (κ:ℂ)).roots)
  change ((plusPoly m (κ:ℂ)).roots.sum).re =
    ((plusPoly m (κ:ℂ)).roots.map Complex.re).sum at heq
  rw [heq] at h
  simpa using h

theorem minus_real_part_sum (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ((minusPoly m (κ:ℂ)).roots.map Complex.re).sum = -κ := by
  have hs := (factors_split m κ hm hκ0 hκ1).2
  have h := congrArg Complex.re (minus_root_sum m (κ:ℂ) hm hs)
  have heq := map_multiset_sum Complex.reAddGroupHom ((minusPoly m (κ:ℂ)).roots)
  change ((minusPoly m (κ:ℂ)).roots.sum).re =
    ((minusPoly m (κ:ℂ)).roots.map Complex.re).sum at heq
  rw [heq] at h
  simpa using h

theorem product_real_part_sum (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    (((TwelveSeats.MomentProductSplit.productPoly m κ).roots.map Complex.re).sum) = -2*κ := by
  have hp := (plus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  have hn := (minus_monic_degree m (κ:ℂ) hm).monic.ne_zero
  rw [TwelveSeats.MomentProductSplit.productPoly, Polynomial.roots_mul (mul_ne_zero hp hn),
    Multiset.map_add, Multiset.sum_add, plus_real_part_sum m κ hm hκ0 hκ1,
    minus_real_part_sum m κ hm hκ0 hκ1]
  ring

end TwelveSeats.MomentRootFirstSum
end

-- Source: MomentSelectedCrossingSum.lean

/-! The selected threshold crossing in each mesh cell has total coordinate
sum -κ. Its connection to the density's interval integral remains separate. -/
noncomputable section
namespace TwelveSeats.MomentSelectedCrossingSum
open TwelveSeats.MomentCosineCells TwelveSeats.MomentProductSplit
  TwelveSeats.MomentSelectedMeshRoots TwelveSeats.MomentRootFirstSum

theorem selected_crossing_sum (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ upper : Fin m → ℂ,
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      (∑ j, (upper j).re) = -κ := by
  classical
  have hupper : ∀ j : Fin m, ∃ z : ℂ,
      z.re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < z.im ∧ (productPoly m κ).IsRoot z :=
    selected_upper_root m κ hm hκ0 hκ1
  obtain ⟨upper, all, hs, hsides, hends, hroots⟩ :=
    sparse_product_indexed m κ hm hupper
  refine ⟨upper, hs, ?_⟩
  have hsum := product_real_part_sum m κ hm hκ0 hκ1
  rw [hroots, Multiset.map_map] at hsum
  change (∑ a : (Fin m × Bool) ⊕ Bool, (all a).re) = -2*κ at hsum
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum
  have hpair (j : Fin m) :
      (∑ b : Bool, (all (.inl (j,b))).re) = 2*(upper j).re := by
    rw [Fintype.sum_bool, hsides j true, hsides j false]
    simp only [Bool.false_eq_true, if_false, if_true, Complex.conj_re]
    ring
  have hend : (∑ b : Bool, (all (.inr b)).re) = 0 := by
    rw [Fintype.sum_bool, hends true, hends false]
    norm_num
  simp_rw [hpair] at hsum
  rw [hend, add_zero, ← Finset.mul_sum] at hsum
  linarith

theorem selected_crossings_have_alternating_levels (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ upper : Fin m → ℂ,
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      (∀ j, TwelveSeats.MomentJoukowskiRealRoots.realNumerator m κ (upper j).re =
        -((-1:ℝ)^j.val)*2*κ) ∧
      (∑ j, (upper j).re) = -κ := by
  obtain ⟨upper, hs, hsum⟩ := selected_crossing_sum m κ hm hκ0 hκ1
  refine ⟨upper, hs, ?_, hsum⟩
  have hκ2 : κ^2 < 1 := by nlinarith
  intro j
  have him := (hs j).2.1
  have hone : upper j ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hneg : upper j ≠ -1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  have hr := (hs j).2.2
  rw [Polynomial.IsRoot.def, productPoly, Polynomial.eval_mul] at hr
  rcases mul_eq_zero.mp hr with hp | hn
  · have hroot : (TwelveSeats.MomentSparseRootCoeffs.plusPoly m (κ:ℂ)).IsRoot (upper j) := hp
    have heven := TwelveSeats.MomentRootMesh.plus_root_has_even_cell
      m j.val κ (upper j) hm j.isLt hκ2 hone hneg hroot (hs j).1
    have hlevel := TwelveSeats.MomentJoukowskiRealRoots.plus_root_projects_to_negative_level
      m κ (upper j) hm hκ2 hone hneg hroot
    rw [heven]
    simpa using hlevel
  · have hroot : (TwelveSeats.MomentSparseRootCoeffs.minusPoly m (κ:ℂ)).IsRoot (upper j) := hn
    have hodd := TwelveSeats.MomentRootMesh.minus_root_has_odd_cell
      m j.val κ (upper j) hm j.isLt hκ2 hone hneg hroot (hs j).1
    have hlevel := TwelveSeats.MomentJoukowskiRealRoots.minus_root_projects_to_positive_level
      m κ (upper j) hm hκ2 hone hneg hroot
    rw [hodd]
    simpa using hlevel

/-- Reflecting the selected crossings gives the opposite threshold in each
reversed cell and a total coordinate sum of κ. -/
theorem reflected_crossings_have_opposite_levels (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ upper : Fin m → ℂ,
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      (∀ j, TwelveSeats.MomentJoukowskiRealRoots.realNumerator m κ (upper j).re =
        -((-1:ℝ)^j.val)*2*κ) ∧
      (∀ j : Fin m, TwelveSeats.MomentJoukowskiRealRoots.realNumerator m κ (-(upper j.rev).re) =
        ((-1:ℝ)^j.val)*2*κ) ∧
      (∑ j, (upper j).re) = -κ ∧ (∑ j : Fin m, -(upper j.rev).re) = κ := by
  classical
  obtain ⟨upper, hs, hlevels, hsum⟩ :=
    selected_crossings_have_alternating_levels m κ hm hκ0 hκ1
  refine ⟨upper, hs, hlevels, ?_, hsum, ?_⟩
  · intro j
    have hidx : j.val + j.rev.val + 1 = m := by
      rw [Fin.val_rev]
      have := j.isLt
      omega
    have hsquare : (-1:ℝ)^j.rev.val * (-1:ℝ)^j.rev.val = 1 := by
      rw [← pow_add]
      norm_num
    have hpow : (-1:ℝ)^m = (-1:ℝ)^j.val * (-1:ℝ)^j.rev.val * (-1) := by
      calc
        _ = (-1:ℝ)^(j.val+j.rev.val+1) :=
          congrArg (fun n : ℕ => (-1:ℝ)^n) hidx.symm
        _ = _ := by rw [pow_add, pow_add]; norm_num
    have hsign : (-1:ℝ)^m * (-1:ℝ)^j.rev.val = -((-1:ℝ)^j.val) := by
      rw [hpow]
      calc
        _ = (-1:ℝ)^j.val * ((-1:ℝ)^j.rev.val * (-1:ℝ)^j.rev.val) * (-1) := by ring
        _ = _ := by rw [hsquare]; ring
    have hpar :
        TwelveSeats.MomentJoukowskiRealRoots.realNumerator m κ (-(upper j.rev).re) =
          (-1:ℝ)^m *
            TwelveSeats.MomentJoukowskiRealRoots.realNumerator m κ (upper j.rev).re :=
      TwelveSeats.MomentChebyshevParity.numerator_parity m (by omega) κ (upper j.rev).re
    rw [hpar, hlevels j.rev]
    linear_combination (-2*κ)*hsign
  · have hrev : (∑ j : Fin m, (upper j.rev).re) = ∑ j : Fin m, (upper j).re := by
      exact Equiv.sum_comp (Fin.revPerm : Fin m ≃ Fin m) (fun j => (upper j).re)
    rw [Finset.sum_neg_distrib, hrev, hsum]
    ring

end TwelveSeats.MomentSelectedCrossingSum
end

-- Source: MomentMeshReflect.lean

/-! Reflection reverses the cosine grid and carries each open mesh cell to
the cell with the reversed finite index. -/
noncomputable section
namespace TwelveSeats.MomentMeshReflect
open TwelveSeats.MomentCosineCells TwelveSeats.MomentCosineSums
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentInteriorKappaRoots

theorem partition_reflect (m j : ℕ) (hm : 0 < m) (hj : j ≤ m) :
    partitionPoint m (m-j) = -partitionPoint m j := by
  unfold partitionPoint angle
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hcast : ((m-j:ℕ):ℝ) = (m:ℝ)-(j:ℝ) := Nat.cast_sub hj
  have hangle : Real.pi*((m-j:ℕ):ℝ)/(m:ℝ) = Real.pi-Real.pi*(j:ℝ)/(m:ℝ) := by
    rw [hcast]
    field_simp
  rw [hangle, Real.cos_pi_sub]

theorem reflect_cell {m : ℕ} (hm : 0 < m) (j : Fin m) (x : ℝ)
    (hx : x ∈ Set.uIoo (partitionPoint m j.rev.val) (partitionPoint m (j.rev.val+1))) :
    -x ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) := by
  have hrev : j.rev.val = m-(j.val+1) := Fin.val_rev j
  have hrev1 : j.rev.val+1 = m-j.val := by rw [hrev]; have := j.isLt; omega
  have hj : j.val ≤ m := by have := j.isLt; omega
  have hj1 : j.val+1 ≤ m := by have := j.isLt; omega
  have hleft := partition_reflect m (j.val+1) hm hj1
  have hright := partition_reflect m j.val hm hj
  rw [← hrev] at hleft
  rw [← hrev1] at hright
  have hsrc : partitionPoint m (j.rev.val+1) < x ∧ x < partitionPoint m j.rev.val := by
    change x ∈ Set.uIoo (gridPoint m j.rev.val) (gridPoint m (j.rev.val+1)) at hx
    rw [Set.uIoo_of_ge (gridPoint_succ_lt hm j.rev.isLt).le] at hx
    exact hx
  change -x ∈ Set.uIoo (gridPoint m j.val) (gridPoint m (j.val+1))
  rw [Set.uIoo_of_ge (gridPoint_succ_lt hm j.isLt).le]
  change partitionPoint m (j.val+1) < -x ∧ -x < partitionPoint m j.val
  constructor <;> linarith

end TwelveSeats.MomentMeshReflect
end

-- Source: MomentRootCount.lean

/-! If a degree-m polynomial has a root in each of m disjoint intervals,
there is at most one root in each interval. -/
noncomputable section
namespace TwelveSeats.MomentRootCount

theorem root_unique_in_disjoint_intervals {m : ℕ} (p : Polynomial ℝ)
    (hdeg : p.natDegree = m) (a b : Fin m → ℝ)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hroots : ∀ i, ∃ x ∈ Set.Ioo (a i) (b i), p.IsRoot x) :
    ∀ i x y, x ∈ Set.Ioo (a i) (b i) → y ∈ Set.Ioo (a i) (b i) →
      p.IsRoot x → p.IsRoot y → x = y := by
  classical
  intro i x y hx hy hxr hyr
  have hp0 : p ≠ 0 := by
    intro hp
    simp [hp] at hdeg
    have hi := i.isLt
    omega
  let r : Fin m → ℝ := fun i => Classical.choose (hroots i)
  have hr : ∀ i, r i ∈ Set.Ioo (a i) (b i) ∧ p.IsRoot (r i) :=
    fun i => Classical.choose_spec (hroots i)
  by_contra hxy
  have hextra : ∃ z, z ∈ Set.Ioo (a i) (b i) ∧ p.IsRoot z ∧ z ≠ r i := by
    by_cases h : x = r i
    · refine ⟨y, hy, hyr, ?_⟩
      intro heq
      exact hxy (h.trans heq.symm)
    · exact ⟨x, hx, hxr, h⟩
  obtain ⟨z, hz, hzr, hzne⟩ := hextra
  have hr_ne : ∀ j, r j ≠ z := by
    intro j
    by_cases hij : j = i
    · subst j
      exact hzne.symm
    · intro heq
      have hzj : z ∈ Set.Ioo (a j) (b j) := by simpa [heq] using (hr j).1
      exact (Set.disjoint_left.mp (hdisj j i hij)) hzj hz
  let f : Fin m ⊕ Unit → ℝ
    | Sum.inl j => r j
    | Sum.inr _ => z
  have hinj : Function.Injective f := by
    intro u v huv
    cases u with
    | inl j =>
      cases v with
      | inl k =>
        have hre : r j = r k := by simpa [f] using huv
        have heq : j = k := by
          by_contra hne
          have hjk : r j ∈ Set.Ioo (a k) (b k) := by simpa [hre] using (hr k).1
          exact (Set.disjoint_left.mp (hdisj j k hne)) (hr j).1 hjk
        exact congrArg Sum.inl heq
      | inr t =>
        exfalso
        apply hr_ne j
        simpa [f] using huv
    | inr t =>
      cases v with
      | inl j =>
        exfalso
        apply hr_ne j
        simpa [f] using huv.symm
      | inr s => cases t; cases s; rfl
  have hsubset : Finset.univ.image f ⊆ p.roots.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hp0]
    cases v with
    | inl j => exact (hr j).2
    | inr t => exact hzr
  have hcard : (Finset.univ.image f).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : m+1 ≤ p.roots.toFinset.card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hrootbound : p.roots.toFinset.card ≤ m := by
    calc
      p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ m := by
        have hc := Polynomial.card_roots hp0
        rw [Polynomial.degree_eq_natDegree hp0, hdeg] at hc
        exact_mod_cast hc
  omega

/-- Roots in m pairwise disjoint intervals exhaust a degree-m polynomial:
it splits over the base field and has no repeated roots. -/
theorem roots_split_and_simple {m : ℕ} (hm : 0 < m) (p : Polynomial ℝ)
    (hdeg : p.natDegree = m) (a b : Fin m → ℝ)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hroots : ∀ i, ∃ x ∈ Set.Ioo (a i) (b i), p.IsRoot x) :
    p.Splits ∧ p.roots.Nodup := by
  classical
  have hp0 : p ≠ 0 := by
    intro hp
    simp [hp] at hdeg
    omega
  let r : Fin m → ℝ := fun i => Classical.choose (hroots i)
  have hr : ∀ i, r i ∈ Set.Ioo (a i) (b i) ∧ p.IsRoot (r i) :=
    fun i => Classical.choose_spec (hroots i)
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hj : r i ∈ Set.Ioo (a j) (b j) := by simpa [hij] using (hr j).1
    exact (Set.disjoint_left.mp (hdisj i j hne)) (hr i).1 hj
  have hsubset : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hp0]
    exact (hr i).2
  have hcard : (Finset.univ.image r).card = m := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : m ≤ p.roots.toFinset.card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hmult : p.roots.card ≤ m := by
    have h := Polynomial.card_roots' p
    simpa [hdeg] using h
  have hfin : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have heq : p.roots.card = p.natDegree := by omega
  refine ⟨Polynomial.splits_iff_card_roots.mpr heq, ?_⟩
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  omega

end TwelveSeats.MomentRootCount
end

-- Source: MomentInteriorKappaUnique.lean

/-! The interior-budget candidate has exactly one crossing of each level
in [-2κ,2κ] on each cosine mesh interval. This alone does not establish
moment identities or optimizer feasibility. -/
noncomputable section
namespace TwelveSeats.MomentInteriorKappaUnique
open TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentInteriorKappaSamples
  TwelveSeats.MomentInteriorKappaRoots TwelveSeats.MomentRootCount

theorem gridPoint_antitone {m a b : ℕ} (hm : 0 < m)
    (hab : a ≤ b) (hbm : b ≤ m) : gridPoint m b ≤ gridPoint m a := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases hab' : a ≤ b
    · exact le_trans (gridPoint_succ_lt hm (by omega)).le (ih hab' (by omega))
    · have ha : a = b+1 := by omega
      subst a
      rfl

theorem mesh_intervals_disjoint {m : ℕ} (hm : 0 < m) :
    ∀ i j : Fin m, i ≠ j →
      Disjoint (Set.Ioo (gridPoint m (i.val+1)) (gridPoint m i.val))
        (Set.Ioo (gridPoint m (j.val+1)) (gridPoint m j.val)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.val+1 ≤ j.val := by omega
    have hg := gridPoint_antitone hm hle (by omega : j.val ≤ m)
    linarith [hxi.1, hxj.2]
  · have hle : j.val+1 ≤ i.val := by omega
    have hg := gridPoint_antitone hm hle (by omega : i.val ≤ m)
    linarith [hxj.1, hxi.2]

theorem unique_level_root {m j : ℕ} (hm : 2 ≤ m) (hjm : j < m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    ∃! x, x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ x = level := by
  let p : Polynomial ℝ := chebyshevPolynomial m κ - Polynomial.C (level/(2:ℝ)^m)
  have hpdeg : p.natDegree = m := by
    dsimp [p]
    rw [Polynomial.natDegree_sub_C, (chebyshev_monic m κ (by omega)).1]
  have hpow : (2:ℝ)^m ≠ 0 := by positivity
  have hroot (x : ℝ) : p.IsRoot x ↔ chebyshevNumerator m κ x = level := by
    have heval : p.eval x = (chebyshevNumerator m κ x - level)/(2:ℝ)^m := by
      simp only [p, chebyshevPolynomial, chebyshevNumerator, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C]
      field_simp
      <;> ring
    rw [Polynomial.IsRoot.def, heval, div_eq_zero_iff]
    simp [hpow, sub_eq_zero]
  have hroots : ∀ i : Fin m, ∃ x ∈ Set.Ioo (gridPoint m (i.val+1))
      (gridPoint m i.val), p.IsRoot x := by
    intro i
    obtain ⟨x, hx, hval⟩ := exists_level_root hm i.isLt κ level hκ hκ1 hlevel
    exact ⟨x, hx, (hroot x).2 hval⟩
  have huniq := root_unique_in_disjoint_intervals p hpdeg
    (fun i : Fin m => gridPoint m (i.val+1))
    (fun i : Fin m => gridPoint m i.val)
    (mesh_intervals_disjoint (by omega : 0 < m)) hroots
  obtain ⟨x, hx, hval⟩ := exists_level_root hm hjm κ level hκ hκ1 hlevel
  refine ⟨x, ⟨hx, hval⟩, ?_⟩
  intro y hy
  exact huniq ⟨j, hjm⟩ y x hy.1 hx ((hroot y).2 hy.2) ((hroot x).2 hval)

/-- The shifted candidate polynomial splits over the reals and all its roots
are simple. This is separate from the still-unproved integral identities. -/
theorem level_polynomial_split_simple {m : ℕ} (hm : 2 ≤ m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    let p := chebyshevPolynomial m κ - Polynomial.C (level/(2:ℝ)^m)
    p.Splits ∧ p.roots.Nodup := by
  let p : Polynomial ℝ := chebyshevPolynomial m κ - Polynomial.C (level/(2:ℝ)^m)
  have hpdeg : p.natDegree = m := by
    dsimp [p]
    rw [Polynomial.natDegree_sub_C, (chebyshev_monic m κ (by omega)).1]
  have hpow : (2:ℝ)^m ≠ 0 := by positivity
  have hroot (x : ℝ) : p.IsRoot x ↔ chebyshevNumerator m κ x = level := by
    have heval : p.eval x = (chebyshevNumerator m κ x - level)/(2:ℝ)^m := by
      simp only [p, chebyshevPolynomial, chebyshevNumerator, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C]
      field_simp
      <;> ring
    rw [Polynomial.IsRoot.def, heval, div_eq_zero_iff]
    simp [hpow, sub_eq_zero]
  have hroots : ∀ i : Fin m, ∃ x ∈ Set.Ioo (gridPoint m (i.val+1))
      (gridPoint m i.val), p.IsRoot x := by
    intro i
    obtain ⟨x, hx, hval⟩ := exists_level_root hm i.isLt κ level hκ hκ1 hlevel
    exact ⟨x, hx, (hroot x).2 hval⟩
  exact roots_split_and_simple (by omega) p hpdeg
    (fun i : Fin m => gridPoint m (i.val+1))
    (fun i : Fin m => gridPoint m i.val)
    (mesh_intervals_disjoint (by omega : 0 < m)) hroots

end TwelveSeats.MomentInteriorKappaUnique
end

-- Source: MomentInteriorRootOrder.lean

/-! The two threshold roots are strictly ordered within every mesh interval
when κ > 0; the order reverses with mesh parity. This is a step toward,
not a proof of, the all-budget moment identities. -/
noncomputable section
namespace TwelveSeats.MomentInteriorRootOrder

open TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentInteriorKappaSamples
  TwelveSeats.MomentInteriorKappaRoots TwelveSeats.MomentInteriorKappaUnique

theorem threshold_root_order_even {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (heven : (-1:ℝ)^j = 1)
    {p q : ℝ}
    (hp : p ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ p = 2*κ)
    (hq : q ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ q = -2*κ) : q < p := by
  have hodd : (-1:ℝ)^(j+1) = -1 := by rw [pow_succ, heven]; norm_num
  have hleft := (grid_sign_by_parity (m := m) (j := j+1) hm (by omega) κ hκ.le hκ1).2 hodd
  have hcont : Continuous (fun x : ℝ => chebyshevNumerator m κ x) := by
    unfold chebyshevNumerator
    fun_prop
  have hmem : -2*κ ∈ Set.Icc (chebyshevNumerator m κ (gridPoint m (j+1)))
      (chebyshevNumerator m κ p) := ⟨hleft.le, by rw [hp.2]; linarith⟩
  obtain ⟨x, hx, hval⟩ :=
    (intermediate_value_Icc hp.1.1.le hcont.continuousOn) hmem
  have hxleft : gridPoint m (j+1) < x := by
    have hne : x ≠ gridPoint m (j+1) := by
      intro heq
      rw [heq] at hval
      linarith
    exact lt_of_le_of_ne hx.1 hne.symm
  have hxright : x < p := by
    have hne : x ≠ p := by
      intro heq
      have hv : chebyshevNumerator m κ p = -2*κ := by simpa [heq] using hval
      linarith [hp.2]
    exact lt_of_le_of_ne hx.2 hne
  have hxmesh : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
    ⟨hxleft, lt_trans hxright hp.1.2⟩
  obtain ⟨_, _, huniq⟩ := unique_level_root hm hj κ (-2*κ) hκ.le hκ1
    ⟨le_rfl, by linarith⟩
  have hqx : q = x := (huniq q ⟨hq.1,hq.2⟩).trans (huniq x ⟨hxmesh,hval⟩).symm
  simpa [hqx] using hxright

theorem threshold_root_order_odd {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (hodd : (-1:ℝ)^j = -1)
    {p q : ℝ}
    (hp : p ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ p = 2*κ)
    (hq : q ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ q = -2*κ) : p < q := by
  have heven : (-1:ℝ)^(j+1) = 1 := by rw [pow_succ, hodd]; norm_num
  have hleft := (grid_sign_by_parity (m := m) (j := j+1) hm (by omega) κ hκ.le hκ1).1 heven
  have hcont : Continuous (fun x : ℝ => chebyshevNumerator m κ x) := by
    unfold chebyshevNumerator
    fun_prop
  have hmem : 2*κ ∈ Set.Icc (chebyshevNumerator m κ q)
      (chebyshevNumerator m κ (gridPoint m (j+1))) := ⟨by rw [hq.2]; linarith, hleft.le⟩
  obtain ⟨x, hx, hval⟩ :=
    (intermediate_value_Icc' hq.1.1.le hcont.continuousOn) hmem
  have hxleft : gridPoint m (j+1) < x := by
    have hne : x ≠ gridPoint m (j+1) := by intro heq; rw [heq] at hval; linarith
    exact lt_of_le_of_ne hx.1 hne.symm
  have hxright : x < q := by
    have hne : x ≠ q := by
      intro heq
      have hv : chebyshevNumerator m κ q = 2*κ := by simpa [heq] using hval
      linarith [hq.2]
    exact lt_of_le_of_ne hx.2 hne
  have hxmesh : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
    ⟨hxleft, lt_trans hxright hq.1.2⟩
  obtain ⟨_, _, huniq⟩ := unique_level_root hm hj κ (2*κ) hκ.le hκ1
    ⟨by linarith, le_rfl⟩
  have hpx : p = x := (huniq p ⟨hp.1,hp.2⟩).trans (huniq x ⟨hxmesh,hval⟩).symm
  simpa [hpx] using hxright

end TwelveSeats.MomentInteriorRootOrder
end

-- Source: MomentCrossingPairs.lean

/-! For an interior threshold each mesh cell has two strictly ordered
crossings. The associated density integrals are a separate obligation. -/
noncomputable section
namespace TwelveSeats.MomentCrossingPairs
open TwelveSeats.MomentCosineCells TwelveSeats.MomentSelectedCrossingSum
  TwelveSeats.MomentMeshReflect TwelveSeats.MomentInteriorRootOrder
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentInteriorKappaRoots
  TwelveSeats.MomentJoukowskiRealRoots TwelveSeats.MomentProductSplit

private theorem crossings_ordered (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (upper : Fin m → ℂ)
    (hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j))
    (ha : ∀ j, realNumerator m κ (upper j).re = -((-1:ℝ)^j.val)*2*κ)
    (hb : ∀ j : Fin m, realNumerator m κ (-(upper j.rev).re) = ((-1:ℝ)^j.val)*2*κ) :
    ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      (-(upper j.rev).re) ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      (upper j).re < -(upper j.rev).re ∧
      realNumerator m κ (upper j).re = -((-1:ℝ)^j.val)*2*κ ∧
      realNumerator m κ (-(upper j.rev).re) = ((-1:ℝ)^j.val)*2*κ := by
  intro j
  have hcellA := (hs j).1
  have hcellB := reflect_cell (by omega : 0 < m) j (upper j.rev).re (hs j.rev).1
  have hcellA' : (upper j).re ∈ Set.Ioo (gridPoint m (j.val+1)) (gridPoint m j.val) := by
    change (upper j).re ∈ Set.uIoo (gridPoint m j.val) (gridPoint m (j.val+1)) at hcellA
    rw [Set.uIoo_of_ge (gridPoint_succ_lt (by omega) j.isLt).le] at hcellA
    exact hcellA
  have hcellB' : (-(upper j.rev).re) ∈ Set.Ioo (gridPoint m (j.val+1)) (gridPoint m j.val) := by
    change (-(upper j.rev).re) ∈ Set.uIoo (gridPoint m j.val) (gridPoint m (j.val+1)) at hcellB
    rw [Set.uIoo_of_ge (gridPoint_succ_lt (by omega) j.isLt).le] at hcellB
    exact hcellB
  refine ⟨hcellA, hcellB, ?_, ha j, hb j⟩
  rcases neg_one_pow_eq_or ℝ j.val with heven | hodd
  · apply threshold_root_order_even hm j.isLt κ hκ0 hκ1 heven
    · refine ⟨hcellB', ?_⟩
      change realNumerator m κ (-(upper j.rev).re) = 2*κ
      have h := hb j
      rw [heven] at h
      simpa using h
    · refine ⟨hcellA', ?_⟩
      change realNumerator m κ (upper j).re = -2*κ
      have h := ha j
      rw [heven] at h
      simpa using h
  · apply threshold_root_order_odd hm j.isLt κ hκ0 hκ1 hodd
    · refine ⟨hcellA', ?_⟩
      change realNumerator m κ (upper j).re = 2*κ
      have h := ha j
      rw [hodd] at h
      simpa using h
    · refine ⟨hcellB', ?_⟩
      change realNumerator m κ (-(upper j.rev).re) = -2*κ
      have h := hb j
      rw [hodd] at h
      simpa using h

theorem ordered_crossing_pairs_with_roots (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ upper : Fin m → ℂ,
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        (-(upper j.rev).re) ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        (upper j).re < -(upper j.rev).re ∧
        realNumerator m κ (upper j).re = -((-1:ℝ)^j.val)*2*κ ∧
        realNumerator m κ (-(upper j.rev).re) = ((-1:ℝ)^j.val)*2*κ) ∧
      (∀ j, 0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      (∑ j, (upper j).re) = -κ ∧ (∑ j : Fin m, -(upper j.rev).re) = κ := by
  obtain ⟨upper, hs, ha, hb, hsumA, hsumB⟩ :=
    reflected_crossings_have_opposite_levels m κ hm hκ0.le hκ1
  exact ⟨upper, crossings_ordered m κ hm hκ0 hκ1 upper hs ha hb,
    fun j => (hs j).2, hsumA, hsumB⟩

theorem ordered_crossing_pairs (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ upper : Fin m → ℂ,
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        (-(upper j.rev).re) ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        (upper j).re < -(upper j.rev).re ∧
        realNumerator m κ (upper j).re = -((-1:ℝ)^j.val)*2*κ ∧
        realNumerator m κ (-(upper j.rev).re) = ((-1:ℝ)^j.val)*2*κ) ∧
      (∑ j, (upper j).re) = -κ ∧ (∑ j : Fin m, -(upper j.rev).re) = κ := by
  obtain ⟨upper, hpairs, _, hsumA, hsumB⟩ :=
    ordered_crossing_pairs_with_roots m κ hm hκ0 hκ1
  exact ⟨upper, hpairs, hsumA, hsumB⟩

end TwelveSeats.MomentCrossingPairs
end

-- Source: MomentUniqueCrossingSigns.lean

/-! A continuous function with a unique threshold crossing in an interval
stays strictly below and above the threshold on the respective sides. -/
noncomputable section
namespace TwelveSeats.MomentUniqueCrossingSigns

theorem sign_on_each_side (f : ℝ → ℝ) (hf : Continuous f)
    (l u a t : ℝ) (hleft : f l < t) (hright : t < f u)
    (hunique : ∀ x ∈ Set.Ioo l u, f x = t → x = a) :
    ∀ x ∈ Set.Ioo l u, (x < a → f x < t) ∧ (a < x → t < f x) := by
  intro x hx
  constructor
  · intro hxa
    by_contra hnot
    have htx : t ≤ f x := le_of_not_gt hnot
    have ht : t ∈ Set.Icc (f l) (f x) := ⟨hleft.le, htx⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.1.le hf.continuousOn ht
    have hcl : l < c := by
      have hne : c ≠ l := by
        intro heq
        rw [heq] at hfc
        linarith
      exact lt_of_le_of_ne hc.1 hne.symm
    have hcu : c < u := lt_of_le_of_lt hc.2 hx.2
    have hca := hunique c ⟨hcl, hcu⟩ hfc
    linarith [hc.2]
  · intro hax
    by_contra hnot
    have hxt : f x ≤ t := le_of_not_gt hnot
    have ht : t ∈ Set.Icc (f x) (f u) := ⟨hxt, hright.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.2.le hf.continuousOn ht
    have hcl : l < c := lt_of_lt_of_le hx.1 hc.1
    have hcu : c < u := by
      have hne : c ≠ u := by
        intro heq
        rw [heq] at hfc
        linarith
      exact lt_of_le_of_ne hc.2 hne
    have hca := hunique c ⟨hcl, hcu⟩ hfc
    linarith [hc.1]

theorem two_crossings_absolute_value (f : ℝ → ℝ) (hf : Continuous f)
    (l u a b t : ℝ) (ht : 0 < t)
    (hleft : f l < -t) (hright : t < f u)
    (huniqueA : ∀ x ∈ Set.Ioo l u, f x = -t → x = a)
    (huniqueB : ∀ x ∈ Set.Ioo l u, f x = t → x = b) :
    ∀ x ∈ Set.Ioo l u,
      (x < a → t < |f x|) ∧
      (a < x → x < b → |f x| < t) ∧
      (b < x → t < |f x|) := by
  intro x hx
  have ha := sign_on_each_side f hf l u a (-t) hleft (by linarith) huniqueA x hx
  have hb := sign_on_each_side f hf l u b t (by linarith) hright huniqueB x hx
  refine ⟨?_, ?_, ?_⟩
  · intro hxa
    exact lt_abs.mpr (Or.inr (by have := ha.1 hxa; linarith))
  · intro hax hxb
    exact abs_lt.mpr ⟨ha.2 hax, hb.1 hxb⟩
  · intro hbx
    exact lt_abs.mpr (Or.inl (hb.2 hbx))

end TwelveSeats.MomentUniqueCrossingSigns
end

-- Source: MomentCellThreshold.lean

/-! Exact active/inactive threshold intervals inside an arbitrary cosine
mesh cell. This does not yet integrate the candidate over all cells. -/
noncomputable section
namespace TwelveSeats.MomentCellThreshold
open TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentInteriorKappaRoots
  TwelveSeats.MomentInteriorKappaUnique TwelveSeats.MomentChebyshevBridge
  TwelveSeats.MomentJoukowskiRealRoots TwelveSeats.MomentUniqueCrossingSigns

theorem cell_oriented_threshold_intervals (m j : ℕ) (κ a b : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ha : a ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (hb : b ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (haval : realNumerator m κ a = -((-1:ℝ)^j)*2*κ)
    (hbval : realNumerator m κ b = ((-1:ℝ)^j)*2*κ) :
    ∀ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      (x < a → (-1:ℝ)^j * realNumerator m κ x < -(2*κ)) ∧
      (a < x → x < b → -(2*κ) < (-1:ℝ)^j * realNumerator m κ x ∧
        (-1:ℝ)^j * realNumerator m κ x < 2*κ) ∧
      (b < x → 2*κ < (-1:ℝ)^j * realNumerator m κ x) := by
  let s : ℝ := (-1)^j
  let g : ℝ → ℝ := fun x => s*realNumerator m κ x
  have hs2 : s*s = 1 := by
    dsimp [s]
    rw [← pow_add]
    norm_num
  have hcont : Continuous g := by
    dsimp [g, realNumerator]
    fun_prop
  have hrangeA : -2*κ ≤ -s*2*κ ∧ -s*2*κ ≤ 2*κ := by
    dsimp [s]
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> constructor <;> linarith
  have hrangeB : -2*κ ≤ s*2*κ ∧ s*2*κ ≤ 2*κ := by
    dsimp [s]
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨rA, hrA, huniqA⟩ := unique_level_root hm hj κ (-s*2*κ) hκ0.le hκ1 hrangeA
  obtain ⟨rB, hrB, huniqB⟩ := unique_level_root hm hj κ (s*2*κ) hκ0.le hκ1 hrangeB
  have ha' : chebyshevNumerator m κ a = -s*2*κ := haval
  have hb' : chebyshevNumerator m κ b = s*2*κ := hbval
  have huniqGA : ∀ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j), g x = -(2*κ) → x = a := by
    intro x hx h
    have h' := congrArg (fun v : ℝ => s*v) h
    dsimp [g] at h'
    rw [← mul_assoc, hs2, one_mul] at h'
    have hxval : chebyshevNumerator m κ x = -s*2*κ := by
      change realNumerator m κ x = -s*2*κ
      linarith
    exact (huniqA x ⟨hx,hxval⟩).trans ((huniqA a ⟨ha,ha'⟩).symm)
  have huniqGB : ∀ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j), g x = 2*κ → x = b := by
    intro x hx h
    have h' := congrArg (fun v : ℝ => s*v) h
    dsimp [g] at h'
    rw [← mul_assoc, hs2, one_mul] at h'
    have hxval : chebyshevNumerator m κ x = s*2*κ := by
      change realNumerator m κ x = s*2*κ
      linarith
    exact (huniqB x ⟨hx,hxval⟩).trans ((huniqB b ⟨hb,hb'⟩).symm)
  have hright : 2*κ < g (gridPoint m j) := by
    have hgrid := grid_sign_by_parity (m := m) (j := j) hm (by omega) κ hκ0.le hκ1
    rcases neg_one_pow_eq_or ℝ j with heven | hodd
    · have h := hgrid.1 heven
      dsimp [g, s]
      rw [heven]
      change 2*κ < realNumerator m κ (gridPoint m j) at h
      simpa using h
    · have h := hgrid.2 hodd
      dsimp [g, s]
      rw [hodd]
      simp only [neg_one_mul]
      change 2*κ < -realNumerator m κ (gridPoint m j)
      change realNumerator m κ (gridPoint m j) < -2*κ at h
      linarith
  have hleft : g (gridPoint m (j+1)) < -(2*κ) := by
    have hgrid := grid_sign_by_parity (m := m) (j := j+1) hm (by omega) κ hκ0.le hκ1
    rcases neg_one_pow_eq_or ℝ j with heven | hodd
    · have hnext : (-1:ℝ)^(j+1) = -1 := by rw [pow_succ, heven]; norm_num
      have h := hgrid.2 hnext
      dsimp [g, s]
      rw [heven]
      simp only [one_mul]
      change realNumerator m κ (gridPoint m (j+1)) < -(2*κ)
      change realNumerator m κ (gridPoint m (j+1)) < -2*κ at h
      linarith
    · have hnext : (-1:ℝ)^(j+1) = 1 := by rw [pow_succ, hodd]; norm_num
      have h := hgrid.1 hnext
      dsimp [g, s]
      rw [hodd]
      simp only [neg_one_mul]
      change -realNumerator m κ (gridPoint m (j+1)) < -(2*κ)
      change 2*κ < realNumerator m κ (gridPoint m (j+1)) at h
      linarith
  intro x hx
  have hA := sign_on_each_side g hcont (gridPoint m (j+1)) (gridPoint m j)
    a (-(2*κ)) hleft (by linarith) huniqGA x hx
  have hB := sign_on_each_side g hcont (gridPoint m (j+1)) (gridPoint m j)
    b (2*κ) (by linarith) hright huniqGB x hx
  dsimp [g, s] at hA hB
  exact ⟨hA.1, fun hax hxb => ⟨hA.2 hax, hB.1 hxb⟩, hB.2⟩

theorem cell_threshold_intervals (m j : ℕ) (κ a b : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ha : a ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (hb : b ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (haval : realNumerator m κ a = -((-1:ℝ)^j)*2*κ)
    (hbval : realNumerator m κ b = ((-1:ℝ)^j)*2*κ) :
    ∀ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      (x < a → 2*κ < |realNumerator m κ x|) ∧
      (a < x → x < b → |realNumerator m κ x| < 2*κ) ∧
      (b < x → 2*κ < |realNumerator m κ x|) := by
  intro x hx
  have hs := cell_oriented_threshold_intervals m j κ a b hm hj hκ0 hκ1 ha hb haval hbval x hx
  have habs : |(-1:ℝ)^j * realNumerator m κ x| = |realNumerator m κ x| := by
    rw [abs_mul, abs_pow]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro hxa
    rw [← habs]
    exact lt_abs.mpr (Or.inr (by have h := hs.1 hxa; linarith))
  · intro hax hxb
    rw [← habs]
    exact abs_lt.mpr (hs.2.1 hax hxb)
  · intro hbx
    rw [← habs]
    exact lt_abs.mpr (Or.inl (hs.2.2 hbx))

end TwelveSeats.MomentCellThreshold
end

-- Source: MomentCellSigned.lean

/-! Exact signs of the candidate density on the three pieces of a mesh cell. -/
noncomputable section
namespace TwelveSeats.MomentCellSigned
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevBridge
  TwelveSeats.MomentChebyshevParity TwelveSeats.MomentJoukowskiRealRoots
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentCellThreshold

private theorem residual_num_div (m : ℕ) (κ x : ℝ) (hm : 1 ≤ m) :
    residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x =
      realNumerator m κ x/(2:ℝ)^m := by
  rw [chebyshev_residual_eval m κ x hm]
  simp only [chebyshevPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, realNumerator]
  rw [div_eq_mul_inv]
  ring

private theorem candidate_high (m : ℕ) (κ x : ℝ) (hm : 1 ≤ m)
    (h : 2*κ < realNumerator m κ x) : candidate m κ x = 1 := by
  have hp : (0:ℝ) < (2:ℝ)^m := by positivity
  have hh : 2*κ/(2:ℝ)^m < residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x := by
    rw [residual_num_div m κ x hm]
    exact (div_lt_div_iff_of_pos_right hp).mpr h
  unfold candidate threshold
  rw [if_pos hh]

private theorem candidate_low (m : ℕ) (κ x : ℝ) (hm : 1 ≤ m) (hκ : 0 ≤ κ)
    (h : realNumerator m κ x < -2*κ) : candidate m κ x = -1 := by
  have hp : (0:ℝ) < (2:ℝ)^m := by positivity
  have hl : residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x < -(2*κ/(2:ℝ)^m) := by
    rw [residual_num_div m κ x hm, ← neg_div]
    apply (div_lt_div_iff_of_pos_right hp).mpr
    linarith
  have hg : 0 ≤ 2*κ/(2:ℝ)^m := by positivity
  have hnot : ¬ (2*κ/(2:ℝ)^m < residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x) := by
    linarith
  unfold candidate threshold
  rw [if_neg hnot, if_pos hl]

private theorem candidate_middle (m : ℕ) (κ x : ℝ) (hm : 1 ≤ m)
    (h : |realNumerator m κ x| < 2*κ) : candidate m κ x = 0 := by
  have hp : (0:ℝ) < (2:ℝ)^m := by positivity
  have hh := abs_lt.mp h
  have hright : residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x < 2*κ/(2:ℝ)^m := by
    rw [residual_num_div m κ x hm]
    exact (div_lt_div_iff_of_pos_right hp).mpr hh.2
  have hleft : -(2*κ/(2:ℝ)^m) < residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x := by
    rw [residual_num_div m κ x hm, ← neg_div]
    apply (div_lt_div_iff_of_pos_right hp).mpr
    linarith [hh.1]
  unfold candidate threshold
  rw [if_neg (not_lt_of_ge hright.le), if_neg (not_lt_of_ge hleft.le)]

theorem cell_candidate_signs (m j : ℕ) (κ a b : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ha : a ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (hb : b ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (haval : realNumerator m κ a = -((-1:ℝ)^j)*2*κ)
    (hbval : realNumerator m κ b = ((-1:ℝ)^j)*2*κ) :
    ∀ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      (x < a → candidate m κ x = -((-1:ℝ)^j)) ∧
      (a < x → x < b → candidate m κ x = 0) ∧
      (b < x → candidate m κ x = (-1:ℝ)^j) := by
  intro x hx
  have horiented := cell_oriented_threshold_intervals m j κ a b hm hj hκ0 hκ1 ha hb haval hbval x hx
  have habs := cell_threshold_intervals m j κ a b hm hj hκ0 hκ1 ha hb haval hbval x hx
  rcases neg_one_pow_eq_or ℝ j with heven | hodd
  · rw [heven] at horiented ⊢
    simp only [one_mul] at horiented
    refine ⟨?_, ?_, ?_⟩
    · intro hxa
      have h := horiented.1 hxa
      apply candidate_low m κ x (by omega) hκ0.le
      linarith
    · intro hax hxb
      exact candidate_middle m κ x (by omega) (habs.2.1 hax hxb)
    · intro hbx
      exact candidate_high m κ x (by omega) (horiented.2.2 hbx)
  · rw [hodd] at horiented ⊢
    simp only [neg_one_mul] at horiented
    refine ⟨?_, ?_, ?_⟩
    · intro hxa
      have h := horiented.1 hxa
      have hh : 2*κ < realNumerator m κ x := by linarith
      simpa using candidate_high m κ x (by omega) hh
    · intro hax hxb
      exact candidate_middle m κ x (by omega) (habs.2.1 hax hxb)
    · intro hbx
      have h := horiented.2.2 hbx
      have hl : realNumerator m κ x < -2*κ := by linarith
      exact candidate_low m κ x (by omega) hκ0.le hl

end TwelveSeats.MomentCellSigned
end

-- Source: LightweightPowerIntegral.lean

/-! A lightweight proof of the interval power integral, avoiding the broad
special-functions integration import. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.LightweightPowerIntegral
open MeasureTheory

theorem integral_pow (u v : ℝ) (k : ℕ) :
    (∫ x in u..v, x^k) = (v^(k+1)-u^(k+1))/((k:ℝ)+1) := by
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t^(k+1)/((k:ℝ)+1)) (x^k) x := by
    intro x
    simpa [Nat.cast_add, Nat.cast_one, hk] using
      (hasDerivAt_pow (k+1) x).div_const ((k:ℝ)+1)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) ((continuous_id.pow k).intervalIntegrable u v)
  simpa only [sub_div] using heq

end TwelveSeats.LightweightPowerIntegral

-- Source: MomentThreePowerIntegral.lean

/-! Integrate a signed constant on the two outer pieces of an interval,
against an arbitrary nonnegative integer power. -/
noncomputable section
namespace TwelveSeats.MomentThreePowerIntegral
open MeasureTheory

theorem integral_signed_outer_powers (f : ℝ → ℝ) (l a b u s : ℝ) (r : ℕ)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u)
    (h₁ : ∀ x ∈ Set.Ioo l a, f x = -s)
    (h₂ : ∀ x ∈ Set.Ioo a b, f x = 0)
    (h₃ : ∀ x ∈ Set.Ioo b u, f x = s) :
    IntervalIntegrable (fun x => x^r*f x) volume l u ∧
      (∫ x in l..u, x^r*f x) =
        s*((u^(r+1)-b^(r+1))-(a^(r+1)-l^(r+1)))/((r:ℝ)+1) := by
  let g : ℝ → ℝ := fun x => x^r*f x
  have heq₁ : Set.EqOn (fun x : ℝ => x^r*(-s)) g (Set.uIoo l a) := by
    rw [Set.uIoo_of_le hla]
    intro x hx
    change x^r*(-s) = x^r*f x
    rw [h₁ x hx]
  have heq₂ : Set.EqOn (fun _ : ℝ => (0:ℝ)) g (Set.uIoo a b) := by
    rw [Set.uIoo_of_le hab]
    intro x hx
    change 0 = x^r*f x
    rw [h₂ x hx]
    ring
  have heq₃ : Set.EqOn (fun x : ℝ => x^r*s) g (Set.uIoo b u) := by
    rw [Set.uIoo_of_le hbu]
    intro x hx
    change x^r*s = x^r*f x
    rw [h₃ x hx]
  have hi₁ : IntervalIntegrable g volume l a :=
    (((continuous_id.pow r).mul continuous_const).intervalIntegrable _ _).congr_uIoo heq₁
  have hi₂ : IntervalIntegrable g volume a b :=
    ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).intervalIntegrable _ _).congr_uIoo heq₂
  have hi₃ : IntervalIntegrable g volume b u :=
    (((continuous_id.pow r).mul continuous_const).intervalIntegrable _ _).congr_uIoo heq₃
  have hv₁ : (∫ x in l..a, g x) = (-s)*((a^(r+1)-l^(r+1))/((r:ℝ)+1)) := by
    rw [intervalIntegral.integral_congr_uIoo heq₁.symm,
      intervalIntegral.integral_mul_const, TwelveSeats.LightweightPowerIntegral.integral_pow]
    ring
  have hv₂ : (∫ x in a..b, g x) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo heq₂.symm, intervalIntegral.integral_const]
    simp
  have hv₃ : (∫ x in b..u, g x) = s*((u^(r+1)-b^(r+1))/((r:ℝ)+1)) := by
    rw [intervalIntegral.integral_congr_uIoo heq₃.symm,
      intervalIntegral.integral_mul_const, TwelveSeats.LightweightPowerIntegral.integral_pow]
    ring
  have h12 := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have h123 := intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃
  refine ⟨(hi₁.trans hi₂).trans hi₃, ?_⟩
  rw [hv₁, hv₂, add_zero] at h12
  rw [← h123, ← h12, hv₃]
  ring

end TwelveSeats.MomentThreePowerIntegral
end

-- Source: MomentCellMoment.lean

/-! An arbitrary power moment of the candidate on one mesh cell. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentCellMoment
open MeasureTheory TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentJoukowskiRealRoots TwelveSeats.MomentInteriorKappaSamples
  TwelveSeats.MomentCellSigned TwelveSeats.MomentThreePowerIntegral

theorem cell_candidate_moment (m j r : ℕ) (κ a b : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ha : a ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (hb : b ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j)) (hab : a < b)
    (haval : realNumerator m κ a = -((-1:ℝ)^j)*2*κ)
    (hbval : realNumerator m κ b = ((-1:ℝ)^j)*2*κ) :
    IntervalIntegrable (fun x => x^r*candidate m κ x) volume
        (gridPoint m (j+1)) (gridPoint m j) ∧
      (∫ x in (gridPoint m (j+1))..(gridPoint m j), x^r*candidate m κ x) =
        (-1:ℝ)^j*((gridPoint m j)^(r+1)-b^(r+1) -
          (a^(r+1)-(gridPoint m (j+1))^(r+1)))/((r:ℝ)+1) := by
  have hseg := cell_candidate_signs m j κ a b hm hj hκ0 hκ1 ha hb haval hbval
  apply integral_signed_outer_powers (candidate m κ)
    (gridPoint m (j+1)) a b (gridPoint m j) ((-1:ℝ)^j) r ha.1.le hab.le hb.2.le
  · intro x hx
    have hxcell : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
      ⟨hx.1, lt_trans hx.2 (lt_trans hab hb.2)⟩
    exact (hseg x hxcell).1 hx.2
  · intro x hx
    have hxcell : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
      ⟨lt_trans ha.1 hx.1, lt_trans hx.2 hb.2⟩
    exact (hseg x hxcell).2.1 hx.1 hx.2
  · intro x hx
    have hxcell : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
      ⟨lt_trans (lt_trans ha.1 hab) hx.1, hx.2⟩
    exact (hseg x hxcell).2.2 hx.1

end TwelveSeats.MomentCellMoment
end

-- Source: MomentDiscreteMomentAlgebra.lean

/-! Finite algebra needed to combine the signed moment integrals over the
cosine cells. No analytic or optimization claim is made here. -/
noncomputable section
namespace TwelveSeats.MomentDiscreteMomentAlgebra

theorem reverse_index_sign {m : ℕ} (j : Fin m) :
    (-1:ℝ)^j.val = -((-1:ℝ)^m * (-1:ℝ)^j.rev.val) := by
  have hidx : j.val+j.rev.val+1=m := by
    rw [Fin.val_rev]
    have := j.isLt
    omega
  have hsquare : (-1:ℝ)^j.rev.val * (-1:ℝ)^j.rev.val = 1 := by
    rw [← pow_add]
    norm_num
  have hpow : (-1:ℝ)^m = (-1:ℝ)^j.val * (-1:ℝ)^j.rev.val * (-1) := by
    calc
      _ = (-1:ℝ)^(j.val+j.rev.val+1) := congrArg (fun n : ℕ => (-1:ℝ)^n) hidx.symm
      _ = _ := by rw [pow_add, pow_add]; norm_num
  have hsign : (-1:ℝ)^m * (-1:ℝ)^j.rev.val = -((-1:ℝ)^j.val) := by
    rw [hpow]
    calc
      _ = (-1:ℝ)^j.val * ((-1:ℝ)^j.rev.val * (-1:ℝ)^j.rev.val) * (-1) := by ring
      _ = _ := by rw [hsquare]; ring
  linarith

theorem reflected_alternating_sum {m : ℕ} (u : Fin m → ℝ) (k : ℕ) :
    (∑ j : Fin m, (-1:ℝ)^j.val * (-u j.rev)^k) =
      -((-1:ℝ)^(m+k)) * (∑ j : Fin m, (-1:ℝ)^j.val * (u j)^k) := by
  have hterm (j : Fin m) :
      (-1:ℝ)^j.val * (-u j.rev)^k =
        -((-1:ℝ)^(m+k)) * ((-1:ℝ)^j.rev.val * (u j.rev)^k) := by
    rw [neg_pow, pow_add, reverse_index_sign j]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hrev : (∑ j : Fin m, (-1:ℝ)^j.rev.val * (u j.rev)^k) =
      ∑ j : Fin m, (-1:ℝ)^j.val * (u j)^k := by
    exact Equiv.sum_comp (Fin.revPerm : Fin m ≃ Fin m)
      (fun j => (-1:ℝ)^j.val * (u j)^k)
  rw [hrev]

theorem alternating_grid_boundary (m k : ℕ) (g : ℕ → ℝ)
    (h0 : g 0 = 1) (hm : g m = -1) :
    (∑ j ∈ Finset.range m, (-1:ℝ)^j*(g j^k+g (j+1)^k)) =
      1-(-1:ℝ)^(m+k) := by
  let f : ℕ → ℝ := fun j => (-1:ℝ)^j*g j^k
  have htel := Finset.sum_range_sub f m
  have hterm (j : ℕ) : (-1:ℝ)^j*(g j^k+g (j+1)^k) = f j-f (j+1) := by
    dsimp [f]
    rw [pow_succ]
    ring
  have hconv :
      (∑ j ∈ Finset.range m, (-1:ℝ)^j*(g j^k+g (j+1)^k)) =
        -(∑ j ∈ Finset.range m, (f (j+1)-f j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hterm]
    ring
  rw [hconv, htel]
  dsimp [f]
  rw [h0, hm, pow_add]
  simp

end TwelveSeats.MomentDiscreteMomentAlgebra
end

-- Source: MomentInteriorMomentFormula.lean

/-! The interior candidate's moment equals a finite alternating root sum.
No global moment-vanishing or objective assertion is assumed. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentInteriorMomentFormula
open MeasureTheory TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentCosineCells TwelveSeats.MomentMeshReflect
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentInteriorKappaRoots
  TwelveSeats.MomentCrossingPairs TwelveSeats.MomentCellMoment
  TwelveSeats.MomentProductSplit TwelveSeats.MomentDiscreteMomentAlgebra

theorem candidate_interior_moment_formula (m r : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ upper : Fin m → ℂ,
      (∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
        0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j)) ∧
      moment (candidate m κ) r =
        (1-(-1:ℝ)^(m+(r+1)))*
          (1-(∑ j : Fin m, (-1:ℝ)^j.val * (upper j).re^(r+1)))/((r:ℝ)+1) := by
  classical
  obtain ⟨upper, hpairs, hroots, _, _⟩ := ordered_crossing_pairs_with_roots m κ hm hκ0 hκ1
  have hs : ∀ j, (upper j).re ∈ Set.uIoo (partitionPoint m j.val) (partitionPoint m (j.val+1)) ∧
      0 < (upper j).im ∧ (productPoly m κ).IsRoot (upper j) := fun j => ⟨(hpairs j).1, hroots j⟩
  refine ⟨upper, hs, ?_⟩
  let a : ℕ → ℝ := fun j => if h : j < m then (upper ⟨j,h⟩).re else 0
  let b : ℕ → ℝ := fun j => if h : j < m then -(upper (Fin.rev ⟨j,h⟩)).re else 0
  let f : ℝ → ℝ := fun x => x^r*candidate m κ x
  let S : ℝ := ∑ j : Fin m, (-1:ℝ)^j.val * (upper j).re^(r+1)
  let D : ℝ := (r:ℝ)+1
  have haSum : (∑ j ∈ Finset.range m, (-1:ℝ)^j * (a j)^(r+1)) = S := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (-1:ℝ)^j * (a j)^(r+1)) m]
    simp [a, S]
  have hbSum : (∑ j ∈ Finset.range m, (-1:ℝ)^j * (b j)^(r+1)) =
      -((-1:ℝ)^(m+(r+1)))*S := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (-1:ℝ)^j * (b j)^(r+1)) m]
    have h := reflected_alternating_sum (fun j : Fin m => (upper j).re) (r+1)
    simpa [b, S] using h
  have hcell (j : ℕ) (hj : j < m) :
      IntervalIntegrable f volume (gridPoint m (j+1)) (gridPoint m j) ∧
      (∫ x in (gridPoint m (j+1))..(gridPoint m j), f x) =
        ((-1:ℝ)^j*((gridPoint m j)^(r+1)-(b j)^(r+1) -
          ((a j)^(r+1)-(gridPoint m (j+1))^(r+1))))/D := by
    let i : Fin m := ⟨j,hj⟩
    obtain ⟨ha, hb, hab, haval, hbval⟩ := hpairs i
    change (upper i).re ∈ Set.uIoo (gridPoint m j) (gridPoint m (j+1)) at ha
    change (-(upper i.rev).re) ∈ Set.uIoo (gridPoint m j) (gridPoint m (j+1)) at hb
    rw [Set.uIoo_of_ge (gridPoint_succ_lt (by omega) hj).le] at ha hb
    have h := cell_candidate_moment m j r κ (upper i).re (-(upper i.rev).re)
      hm hj hκ0 hκ1 ha hb hab haval hbval
    simpa [a, b, f, D, hj, i] using h
  have hlocal (j : ℕ) (hj : j < m) :
      IntervalIntegrable f volume (gridPoint m j) (gridPoint m (j+1)) := (hcell j hj).1.symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := gridPoint m) (n := m) hlocal
  have hzero : gridPoint m 0 = 1 := by simp [gridPoint, gridAngle]
  have hlast : gridPoint m m = -1 := by
    have h := partition_reflect m 0 (by omega) (by omega)
    simpa [partitionPoint, TwelveSeats.MomentCosineSums.angle, gridPoint, gridAngle] using h
  rw [hzero, hlast] at hsum
  have hpieces :
      (∑ j ∈ Finset.range m, ∫ x in (gridPoint m j)..(gridPoint m (j+1)), f x) =
      -(∑ j ∈ Finset.range m, ((-1:ℝ)^j*((gridPoint m j)^(r+1)-(b j)^(r+1) -
        ((a j)^(r+1)-(gridPoint m (j+1))^(r+1))))/D) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_symm, (hcell j (Finset.mem_range.mp hj)).2]
  have hgrid := alternating_grid_boundary m (r+1) (gridPoint m) hzero hlast
  have hnum :
      (∑ j ∈ Finset.range m, (-1:ℝ)^j*((gridPoint m j)^(r+1)-(b j)^(r+1) -
        ((a j)^(r+1)-(gridPoint m (j+1))^(r+1)))) =
      (1-(-1:ℝ)^(m+(r+1)))*(1-S) := by
    have hrewrite : ∀ j, (-1:ℝ)^j*((gridPoint m j)^(r+1)-(b j)^(r+1) -
        ((a j)^(r+1)-(gridPoint m (j+1))^(r+1))) =
      (-1:ℝ)^j*((gridPoint m j)^(r+1)+(gridPoint m (j+1))^(r+1)) -
        (-1:ℝ)^j*(a j)^(r+1) - (-1:ℝ)^j*(b j)^(r+1) := by
      intro j
      ring
    simp_rw [hrewrite, Finset.sum_sub_distrib, hgrid, haSum, hbSum]
    ring
  unfold moment
  change (∫ x in (-1:ℝ)..1, f x) = _
  rw [intervalIntegral.integral_symm, ← hsum, hpieces, ← Finset.sum_div, hnum]
  dsimp [D, S]
  ring

end TwelveSeats.MomentInteriorMomentFormula
end

-- Source: MomentClosedInterior.lean

/-! Exact objective of the interior Chebyshev threshold candidate. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentClosedInterior
open scoped BigOperators
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentInteriorMomentFormula TwelveSeats.MomentAlternatingHighGap

theorem interior_candidate_closed_objective (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    moment (candidate m κ) m = (2:ℝ)^(1-(m:ℤ))*(1-κ^2) := by
  obtain ⟨upper, hroot, hformula⟩ := candidate_interior_moment_formula m m κ hm hκ0 hκ1
  have hsum := alternating_crossing_high_identity m κ hm hκ0.le hκ1 upper hroot
  have hodd : (-1:ℝ)^(m+(m+1)) = -1 := by
    have hindex : m+(m+1) = 2*m+1 := by omega
    rw [hindex, pow_add, pow_mul]
    norm_num
  rw [hodd] at hformula
  have hpow : (2:ℝ) ^ (1-(m:ℤ)) = 2/(2:ℝ)^m := by
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  rw [hpow]
  have hp : (2:ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hN : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp at hformula hsum ⊢
  have hprod := congrArg (fun t : ℝ => t * (2:ℝ)^m) hformula
  apply mul_left_cancel₀ hN
  nlinarith [hprod, hsum]

end TwelveSeats.MomentClosedInterior
end

-- Source: MomentAllOrderProof.lean

/-! All-order full-budget theorem in the requested normalization.

The dual argument is unconditional once candidate feasibility is established.
This file exposes, rather than assumes silently, the remaining candidate
identities: mass, all lower moments, and the objective value. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentAllOrderProof

open MeasureTheory TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity

/-- The all-order candidate at budget parameter κ. -/
def candidate (m : ℕ) (κ : ℝ) : ℝ → ℝ :=
  TwelveSeats.MomentChebyshevParity.candidate m κ

/-- Away from the finitely many roots of the monic candidate polynomial, the
zero-threshold candidate has absolute value one. -/
theorem zero_parameter_abs_ae_one (m : ℕ) (hm : 1 ≤ m) :
    (∀ᵐ x ∂volume, |candidate m 0 x| = 1) := by
  have hmonic := TwelveSeats.MomentChebyshevBridge.chebyshev_monic m 0 hm
  have hp : TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial m 0 ≠ 0 := by
    intro hz
    have := congrArg Polynomial.natDegree hz
    rw [Polynomial.natDegree_zero, hmonic.1] at this
    omega
  have hfinite := Polynomial.finite_setOfPred_isRoot hp
  rw [MeasureTheory.ae_iff]
  have hnull := hfinite.measure_zero volume
  apply MeasureTheory.Measure.mono_null
  · intro x hx
    change |candidate m 0 x| ≠ 1 at hx
    have hc : candidate m 0 x =
        TwelveSeats.MomentGeneralDual.threshold m
          (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial m 0).coeff i) 0 x := by
      simp [candidate, TwelveSeats.MomentChebyshevParity.candidate]
    have hres :
        TwelveSeats.MomentGeneralDual.residual m
          (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial m 0).coeff i) x = 0 := by
      by_contra hne
      have hval : |candidate m 0 x| = 1 := by
        rw [hc]
        unfold TwelveSeats.MomentGeneralDual.threshold
        split_ifs <;> norm_num at *
        exact hne (le_antisymm ‹_› ‹_›)

      exact hx hval
    have hxroot : (TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial m 0).IsRoot x := by
      rw [Polynomial.IsRoot.def,
        ← TwelveSeats.MomentChebyshevBridge.chebyshev_residual_eval m 0 x hm]
      exact hres
    exact hxroot
  · exact hnull


/-- The candidate numerator at κ=1 is twice the first-kind Chebyshev
polynomial; the trigonometric representation gives its sharp interval bound. -/
theorem chebyshev_numerator_one_bound (m : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |TwelveSeats.MomentChebyshevBridge.chebyshevNumerator m 1 x| ≤ 2 := by
  have hidx : ((m : ℤ) - 2) + 2 = (m : ℤ) := by omega
  have hid := congrArg (fun p : Polynomial ℝ => p.eval x)
    (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ ((m : ℤ) - 2))
  rw [hidx] at hid
  have hθcos : Real.cos (Real.arccos x) = x :=
    Real.cos_arccos hx.1 hx.2
  have hT :
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x =
        Real.cos ((m : ℤ) * Real.arccos x) := by
    calc
      _ = (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos (Real.arccos x)) := by
        rw [hθcos]
      _ = _ := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (m : ℤ)
  have hnum :
      TwelveSeats.MomentChebyshevBridge.chebyshevNumerator m 1 x =
        2 * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
    unfold TwelveSeats.MomentChebyshevBridge.chebyshevNumerator
    simp only [one_pow, one_mul]
    rw [Polynomial.eval_sub, Polynomial.eval_mul] at hid
    rw [show Polynomial.eval x (2 : Polynomial ℝ) = (2 : ℝ) by simp] at hid
    exact hid.symm
  rw [hnum, hT]
  have hcos : |Real.cos ((m : ℤ) * Real.arccos x)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

/-- At κ=1 the candidate is zero throughout the interval, hence has zero mass
and every moment. -/
theorem one_parameter_candidate_zero
    (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    candidate m 1 x = 0 := by
  have hsupport :=
    TwelveSeats.MomentChebyshevBridge.chebyshev_support m 1 x (by norm_num)
      (TwelveSeats.MomentChebyshevBridge.chebyshev_monic m 1 hm).1
      (TwelveSeats.MomentChebyshevBridge.chebyshev_monic m 1 hm).2
  have hnot : ¬ candidate m 1 x ≠ 0 := by
    intro hne
    have hlarge := hsupport.mp hne
    have hb := chebyshev_numerator_one_bound m x hx
    linarith
  exact not_ne_iff.mp hnot

/-- Every moment of the κ=1 candidate is zero. -/
theorem one_parameter_moment_zero (m k : ℕ) (hm : 1 ≤ m) :
    moment (candidate m 1) k = 0 := by
  unfold moment
  have h : (∫ x in (-1:ℝ)..1, x^k * candidate m 1 x) =
      ∫ x in (-1:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hxI
    have hx' : x ∈ Set.Ioc (-1:ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hxI
    have hx : x ∈ Set.Icc (-1:ℝ) 1 :=
      ⟨hx'.1.le, hx'.2⟩
    rw [one_parameter_candidate_zero m hm x hx]
    simp
  rw [h]
  simp

/-- The κ=1 candidate has zero total variation mass. -/
theorem one_parameter_mass_zero (m : ℕ) (hm : 1 ≤ m) :
    mass (candidate m 1) = 0 := by
  unfold mass
  have h : (∫ x in (-1:ℝ)..1, |candidate m 1 x|) =
      ∫ x in (-1:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hxI
    have hx' : x ∈ Set.Ioc (-1:ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hxI
    have hx : x ∈ Set.Icc (-1:ℝ) 1 :=
      ⟨hx'.1.le, hx'.2⟩
    rw [one_parameter_candidate_zero m hm x hx]
    simp
  rw [h]
  simp

/-- At κ=0 the candidate uses the whole interval budget. -/
theorem zero_parameter_mass (m : ℕ) (hm : 1 ≤ m) :
    mass (candidate m 0) = 2 := by
  unfold mass
  have hcongr : (∫ x in (-1:ℝ)..1, |candidate m 0 x|) =
      ∫ x in (-1:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [zero_parameter_abs_ae_one m hm] with x hx hxI
    exact hx
  rw [hcongr, intervalIntegral.integral_const]
  norm_num [smul_eq_mul]

/-- The all-order candidate, given the exact identities to be checked for the
specified m and κ, is optimal against every density using at most the budget. -/
theorem normalized_all_order_optimal
    (m : ℕ) (hm : 1 ≤ m) (κ : ℝ) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hmass : mass (candidate m κ) = 2 * (1 - κ))
    (hmoments : ∀ k < m, moment (candidate m κ) k = 0)
    (hvalue : moment (candidate m κ) m =
      2 ^ (1 - (m : ℤ)) * (2 * (1 - κ) - (2 * (1 - κ))^2 / 4))
    (f : ℝ → ℝ)
    (hf : FeasibleBudget m (2 * (1 - κ)) f) :
    |moment f m| ≤
      2 ^ (1 - (m : ℤ)) * (2 * (1 - κ) - (2 * (1 - κ))^2 / 4) := by
  have hz : Feasible m (2 * (1 - κ)) (candidate m κ) := by
    apply threshold_feasible_of_mass_moments
    · exact hmass
    · exact hmoments
  rw [← hvalue]
  exact TwelveSeats.MomentChebyshevBridge.feasible_chebyshev_budget_is_optimal
    m κ (2 * (1 - κ)) hκ₀ hz f hf

/-- The κ=1 endpoint is the zero-budget optimum for every positive order. -/
theorem one_parameter_zero_budget_optimal
    (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ)
    (hf : FeasibleBudget m 0 f) :
    |moment f m| ≤ 0 := by
  have hmoments : ∀ k < m, moment (candidate m 1) k = 0 := by
    intro k hk
    exact one_parameter_moment_zero m k hm
  have hvalue : moment (candidate m 1) m =
      2 ^ (1 - (m : ℤ)) * (2 * (1 - 1) - (2 * (1 - 1))^2 / 4) := by
    rw [one_parameter_moment_zero m m hm]
    norm_num
  have hf' : FeasibleBudget m (2 * (1 - 1)) f := by simpa using hf
  have h := normalized_all_order_optimal m hm 1 (by norm_num) (by norm_num)
    (by rw [one_parameter_mass_zero m hm]; norm_num) hmoments hvalue f hf'
  simpa using h


end TwelveSeats.MomentAllOrderProof

-- Source: MomentHalfSum.lean

/-! The half-period trapezoidal sum associated with the full-period Fourier
sum. This is still a finite sum and does not claim any integral evaluation. -/
noncomputable section
namespace TwelveSeats.MomentHalfSum
open Finset TwelveSeats.MomentCosineSums

def sample (n s j : ℕ) : ℝ := (-1:ℝ)^j * (2*Real.cos (angle n j))^s

theorem sample_reflect {n s j : ℕ} (hn : 0<n) (hj : j ≤ 2*n) :
    sample n s (2*n-j) = sample n s j := by
  have hangle : angle n (2*n-j) = 2*Real.pi - angle n j := by
    unfold angle
    rw [Nat.cast_sub hj]
    push_cast
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp
    <;> ring
  have hpar : (2*n-j)%2 = j%2 := by omega
  unfold sample
  rw [hangle, Real.cos_two_pi_sub,
    neg_one_pow_eq_pow_mod_two (2*n-j), neg_one_pow_eq_pow_mod_two j, hpar]

theorem reflect_sum {n : ℕ} (hn : 0<n) (f : ℕ → ℝ)
    (hreflect : ∀ j, 0<j → j≤n → f (2*n-j) = f j) :
    ∑ j ∈ range (2*n), f j =
      f 0 + f n + 2 * ∑ j ∈ range (n-1), f (j+1) := by
  have hfirst : (∑ j ∈ range n, f j) =
      f 0 + ∑ j ∈ range (n-1), f (j+1) := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [Finset.sum_range_succ']
    ring
  have htail : (∑ j ∈ range (n-1), f (n+(j+1))) =
      ∑ j ∈ range (n-1), f (j+1) := by
    calc
      _ = ∑ j ∈ range (n-1), f (n-1-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hjpos : 0 < n-1-j := by omega
        have hjle : n-1-j ≤ n := by omega
        have h := hreflect (n-1-j) hjpos hjle
        convert h using 1 <;> congr 1 <;> omega
      _ = ∑ j ∈ range (n-1), f ((n-1)-1-j+1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        congr 1
        omega
      _ = ∑ j ∈ range (n-1), f (j+1) :=
        Finset.sum_range_reflect (fun j => f (j+1)) (n-1)
  have hlast : (∑ j ∈ range n, f (n+j)) =
      f n + ∑ j ∈ range (n-1), f (j+1) := by
    calc
      (∑ j ∈ range n, f (n+j)) =
          ∑ j ∈ range ((n-1)+1), f (n+j) := by
        rw [show (n-1)+1 = n by omega]
      _ = (∑ j ∈ range (n-1), f (n+(j+1))) + f n := by
        rw [Finset.sum_range_succ']
        simp
      _ = f n + ∑ j ∈ range (n-1), f (j+1) := by rw [htail]; ring
  rw [show 2*n = n+n by omega, Finset.sum_range_add, hfirst, hlast]
  ring

/-- Alternating interval differences telescope to the trapezoidal boundary
expression. This is an algebraic identity for arbitrary samples, independent
of any regularity or integration assumptions. -/
theorem alternating_telescope {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ j ∈ range n, (-1:ℝ)^j * (f j - f (j+1))) =
      f 0 + (-1:ℝ)^n * f n +
        2 * ∑ j ∈ range (n-1), (-1:ℝ)^(j+1) * f (j+1) := by
  have hterm : ∀ j, (-1:ℝ)^j * (f j - f (j+1)) =
      (-1:ℝ)^j * f j + (-1:ℝ)^(j+1) * f (j+1) := by
    intro j
    rw [pow_succ]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hfirst : (∑ j ∈ range n, (-1:ℝ)^j * f j) =
      f 0 + ∑ j ∈ range (n-1), (-1:ℝ)^(j+1) * f (j+1) := by
    conv_lhs => rw [show n = (n-1)+1 by omega]
    rw [Finset.sum_range_succ']
    simp
    ring
  have hlast : (∑ j ∈ range n, (-1:ℝ)^(j+1) * f (j+1)) =
      (∑ j ∈ range (n-1), (-1:ℝ)^(j+1) * f (j+1)) +
        (-1:ℝ)^n * f n := by
    calc
      (∑ j ∈ range n, (-1:ℝ)^(j+1) * f (j+1)) =
          ∑ j ∈ range ((n-1)+1), (-1:ℝ)^(j+1) * f (j+1) := by
        rw [show (n-1)+1 = n by omega]
      _ = _ := by
        rw [Finset.sum_range_succ]
        rw [show (n-1)+1 = n by omega]
  rw [hfirst, hlast]
  ring

/-- Twice the half-period trapezoidal sum. -/
def trapezoid (n s : ℕ) : ℝ :=
  sample n s 0 + sample n s n +
    2 * ∑ j ∈ range (n-1), sample n s (j+1)

/-- The alternating sum of cosine-power differences between adjacent
partition points is exactly the trapezoidal expression. -/
theorem cosine_interval_difference {n s : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, (-1:ℝ)^j *
      ((2*Real.cos (angle n j))^s - (2*Real.cos (angle n (j+1)))^s)) =
      trapezoid n s := by
  rw [alternating_telescope hn]
  simp [trapezoid, sample]

/-- All subcritical trapezoidal sums vanish. -/
theorem trapezoid_zero {n s : ℕ} (hn : 0<n) (hs : s<n) :
    trapezoid n s = 0 := by
  have h := reflect_sum hn (sample n s)
    (fun j hj hj' => sample_reflect hn (by omega))
  unfold trapezoid
  rw [← h]
  exact alternating_cosine_power_sum_zero hn hs

/-- The first critical trapezoidal sum is exactly `4n`. -/
theorem trapezoid_endpoint {n : ℕ} (hn : 0<n) :
    trapezoid n n = 4*(n:ℝ) := by
  have h := reflect_sum hn (sample n n)
    (fun j hj hj' => sample_reflect hn (by omega))
  unfold trapezoid
  rw [← h]
  exact alternating_cosine_power_sum_endpoint hn

end TwelveSeats.MomentHalfSum
end

-- Source: MomentIntervalBridge.lean

/-! Conditional integration bridge. The only sign assumption explicitly says
that the function is the alternating constant on every open cosine subinterval;
no claim that a particular polynomial has this sign is made here. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentIntervalBridge
open Finset MeasureTheory TwelveSeats.MomentCosineSums TwelveSeats.MomentHalfSum

def partitionPoint (n j : ℕ) : ℝ := Real.cos (angle n j)

theorem partition_left (n : ℕ) : partitionPoint n 0 = 1 := by
  simp [partitionPoint, angle]

theorem partition_right {n : ℕ} (hn : 0<n) : partitionPoint n n = -1 := by
  unfold partitionPoint angle
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hangle : Real.pi * (n:ℝ) / (n:ℝ) = Real.pi := by field_simp
  rw [hangle, Real.cos_pi]

/-- If a function has alternating signs on the open subintervals of the
cosine partition, its power moment equals the sum of endpoint differences. -/
theorem piecewise_moment_difference {n : ℕ} (hn : 0 < n) (k : ℕ) (f : ℝ → ℝ)
    (hsign : ∀ j < n, ∀ x ∈ Set.uIoo (partitionPoint n j) (partitionPoint n (j+1)),
      f x = (-1:ℝ)^j) :
    TwelveSeats.MomentGeneralDual.moment f k =
      (∑ j ∈ range n, (-1:ℝ)^j *
        ((partitionPoint n j)^(k+1) - (partitionPoint n (j+1))^(k+1))) /
          ((k:ℝ)+1) := by
  have heq (j : ℕ) (hj : j < n) :
      Set.EqOn (fun x : ℝ => x^k * (-1:ℝ)^j) (fun x => x^k * f x)
        (Set.uIoo (partitionPoint n j) (partitionPoint n (j+1))) := by
    intro x hx
    change x^k * (-1:ℝ)^j = x^k * f x
    rw [hsign j hj x hx]
  have hcont (j : ℕ) : Continuous (fun x : ℝ => x^k * (-1:ℝ)^j) :=
    (continuous_id.pow k).mul continuous_const
  have hlocal (j : ℕ) (hj : j < n) : IntervalIntegrable (fun x : ℝ => x^k*f x)
      volume (partitionPoint n j) (partitionPoint n (j+1)) :=
    ((hcont j).intervalIntegrable _ _).congr_uIoo (heq j hj)
  have hsegment (j : ℕ) (hj : j<n) :
      (∫ x in (partitionPoint n j)..(partitionPoint n (j+1)), x^k * f x) =
      (-1:ℝ)^j * (((partitionPoint n (j+1))^(k+1) -
        (partitionPoint n j)^(k+1)) / ((k:ℝ)+1)) := by
    rw [intervalIntegral.integral_congr_uIoo (heq j hj).symm]
    rw [intervalIntegral.integral_mul_const, TwelveSeats.LightweightPowerIntegral.integral_pow]
    ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := partitionPoint n) (n := n) hlocal
  rw [partition_left, partition_right hn] at hsum
  have hreverse : TwelveSeats.MomentGeneralDual.moment f k =
      -(∫ x in (1:ℝ)..(-1:ℝ), x^k * f x) := by
    unfold TwelveSeats.MomentGeneralDual.moment
    rw [intervalIntegral.integral_symm]
  have hsum' :
      (∑ j ∈ range n, ∫ x in (partitionPoint n j)..(partitionPoint n (j+1)), x^k * f x) =
      ∑ j ∈ range n, (-1:ℝ)^j *
        (((partitionPoint n (j+1))^(k+1) - (partitionPoint n j)^(k+1)) /
          ((k:ℝ)+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hsegment j (Finset.mem_range.mp hj)
  rw [hreverse, ← hsum, hsum', Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The moment of any function with the stated alternating signs is the
normalized half-period trapezoid. The hypothesis remains explicit until the
specific Chebyshev candidate's signs have been proved. -/
theorem piecewise_moment_trapezoid {n : ℕ} (hn : 0 < n) (k : ℕ) (f : ℝ → ℝ)
    (hsign : ∀ j < n, ∀ x ∈ Set.uIoo (partitionPoint n j) (partitionPoint n (j+1)),
      f x = (-1:ℝ)^j) :
    TwelveSeats.MomentGeneralDual.moment f k =
      trapezoid n (k+1) / (((k:ℝ)+1) * 2^(k+1)) := by
  have hscaled : (2:ℝ)^(k+1) *
      (∑ j ∈ range n, (-1:ℝ)^j *
        ((partitionPoint n j)^(k+1) - (partitionPoint n (j+1))^(k+1))) =
      trapezoid n (k+1) := by
    rw [← cosine_interval_difference hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [partitionPoint, mul_pow]
    ring
  rw [piecewise_moment_difference hn k f hsign, ← hscaled]
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have hp : (2:ℝ)^(k+1) ≠ 0 := by positivity
  field_simp
  <;> ring

end TwelveSeats.MomentIntervalBridge
end

-- Source: MomentFullBudgetFromSigns.lean

/-! Reduction of the full-budget optimality theorem to the one remaining
Chebyshev sign-cell identity. The sign-cell identity is an explicit premise. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentFullBudgetFromSigns
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentAllOrderProof
  TwelveSeats.MomentIntervalBridge

theorem full_budget_optimal_of_sign_cells
    (m : ℕ) (hm : 1 ≤ m)
    (hsign : ∀ j < m+1,
      ∀ x ∈ Set.uIoo (partitionPoint (m+1) j) (partitionPoint (m+1) (j+1)),
        candidate m 0 x = (-1:ℝ)^j)
    (f : ℝ → ℝ) (hf : FeasibleBudget m 2 f) :
    |moment f m| ≤ 2 ^ (1 - (m : ℤ)) := by
  have hmoments : ∀ k < m, moment (candidate m 0) k = 0 := by
    intro k hk
    have hbridge := piecewise_moment_trapezoid (n := m+1) (by omega)
      k (candidate m 0) hsign
    rw [hbridge, TwelveSeats.MomentHalfSum.trapezoid_zero (by omega) (by omega)]
    simp
  have hvalue : moment (candidate m 0) m = 2 ^ (1 - (m : ℤ)) := by
    rw [piecewise_moment_trapezoid (n := m+1) (by omega) m (candidate m 0) hsign,
      TwelveSeats.MomentHalfSum.trapezoid_endpoint (by omega)]
    have hp : (2:ℝ) ^ (1 - (m:ℤ)) = 2 / 2^m := by
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    rw [hp, pow_succ]
    have hm0 : (m:ℝ)+1 ≠ 0 := by positivity
    have hp0 : (2:ℝ)^m ≠ 0 := by positivity
    push_cast
    field_simp
    <;> ring
  have hf' : FeasibleBudget m (2 * (1 - 0)) f := by simpa using hf
  have h := normalized_all_order_optimal m hm 0 (by norm_num) (by norm_num)
    (by simpa using zero_parameter_mass m hm) hmoments (by rw [hvalue]; norm_num) f hf'
  norm_num at h
  exact h

end TwelveSeats.MomentFullBudgetFromSigns
end

-- Source: MomentFullMassProof.lean

/-! Full-budget endpoint facts.  The symmetry argument settles the moments
whose parity differs from the objective order; matching-parity moments remain
an explicit input here, rather than being silently inferred from symmetry. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentFullMassProof

open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
open TwelveSeats.MomentAllOrderProof

abbrev zeroCandidate (m : ℕ) : ℝ → ℝ :=
  TwelveSeats.MomentAllOrderProof.candidate m 0

/-- At zero threshold the candidate uses the full interval budget. -/
theorem full_mass (m : ℕ) (hm : 1 ≤ m) :
    mass (zeroCandidate m) = 2 := by
  exact zero_parameter_mass m hm

/-- For even order, symmetry proves every odd lower moment is zero. -/
theorem even_order_odd_lower_moments (m : ℕ) (hm : 1 ≤ m)
    (he : Even m) :
    ∀ k < m, Odd k → moment (zeroCandidate m) k = 0 := by
  intro k hk hodd
  exact odd_moment_of_even_order m k hm he hodd 0

/-- For odd order, symmetry proves every even lower moment is zero. -/
theorem odd_order_even_lower_moments (m : ℕ) (hm : 1 ≤ m)
    (ho : Odd m) :
    ∀ k < m, Even k → moment (zeroCandidate m) k = 0 := by
  intro k hk heven
  exact even_moment_of_odd_order m k hm ho heven 0 (by norm_num)

/-- The endpoint is optimal once the as-yet unproved matching-parity moments
and the objective value are supplied.  This isolates exactly the remaining
analytic obligations, without claiming parity erases them. -/
theorem full_budget_optimal_of_matching_moments
    (m : ℕ) (hm : 1 ≤ m)
    (hmatch : ∀ k < m, (Even m ↔ Even k) → moment (zeroCandidate m) k = 0)
    (hvalue : moment (zeroCandidate m) m = 2 ^ (1 - (m : ℤ)))
    (f : ℝ → ℝ) (hf : FeasibleBudget m 2 f) :
    |moment f m| ≤ 2 ^ (1 - (m : ℤ)) := by
  have hmom : ∀ k < m, moment (zeroCandidate m) k = 0 := by
    intro k hk
    by_cases he : Even m
    · by_cases hek : Even k
      · exact hmatch k hk (by simp [he, hek])
      · exact even_order_odd_lower_moments m hm he k hk
          (Nat.not_even_iff_odd.mp hek)
    · by_cases hek : Even k
      · exact odd_order_even_lower_moments m hm
          (Nat.not_even_iff_odd.mp he) k hk hek
      · exact hmatch k hk (by simp [he, hek])
  have hval : moment (zeroCandidate m) m =
      2 ^ (1 - (m : ℤ)) * (2 * (1 - 0) - (2 * (1 - 0))^2 / 4) := by
    rw [hvalue]
    norm_num
  have hf' : FeasibleBudget m (2 * (1 - 0)) f := by simpa using hf
  have hout := normalized_all_order_optimal m hm 0 (by norm_num) (by norm_num)
    (by simpa using full_mass m hm) hmom hval f hf'
  norm_num at hout ⊢
  exact hout




/-- The first-order endpoint objective is attained exactly. -/
theorem first_order_objective :
    moment (zeroCandidate 1) 1 = 1 := by
  have hres (x : ℝ) :
      TwelveSeats.MomentGeneralDual.residual 1
          (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial 1 0).coeff i) x = x := by
    rw [TwelveSeats.MomentChebyshevBridge.chebyshev_residual_eval 1 0 x (by omega)]
    simp [TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial]
  have hc (x : ℝ) :
      zeroCandidate 1 x = (if 0 < x then 1 else if x < 0 then -1 else 0) := by
    change TwelveSeats.MomentGeneralDual.threshold 1
      (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial 1 0).coeff i)
      (2 * 0 / (2:ℝ)^1) x = _
    rw [TwelveSeats.MomentGeneralDual.threshold]
    rw [hres]
    norm_num
  unfold TwelveSeats.MomentGeneralDual.moment
  simp only [pow_one]
  have hcongr : (∫ x in (-1:ℝ)..1, x * zeroCandidate 1 x) =
      ∫ x in (-1:ℝ)..1, |x| := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hx
    rw [hc]
    by_cases h : x = 0
    · simp [h]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [if_neg (not_lt_of_ge (le_of_lt hlt)), if_pos hlt]
        rw [abs_of_neg hlt]
        ring
      · simp [hgt, abs_of_pos hgt]
  rw [hcongr]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := (-1:ℝ)) (b := (0:ℝ)) (c := (1:ℝ))
    (f := fun x : ℝ => |x|)
    (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) (-1:ℝ) 0)
    (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) 0 (1:ℝ))
  rw [← hsplit]
  have hleft : (∫ x in (-1:ℝ)..0, |x|) =
      ∫ x in (-1:ℝ)..0, -x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hx
    have hx' : x ≤ 0 := by
      have := hx.2
      simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)] using this
    rw [abs_of_nonpos hx']
  have hright : (∫ x in (0:ℝ)..1, |x|) =
      ∫ x in (0:ℝ)..1, x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hx
    have hx' : 0 ≤ x := by
      have := hx.1
      exact le_of_lt (by
        simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using this)
    rw [abs_of_nonneg hx']
  have hpow (a b : ℝ) :
      (∫ x in a..b, x) = (b^2 - a^2) / 2 := by
    have h := TwelveSeats.LightweightPowerIntegral.integral_pow a b 1
    norm_num at h ⊢
    exact h
  rw [hleft, hright, intervalIntegral.integral_neg, hpow, hpow]
  norm_num

/-- If the missing interval-to-trapezoid identity is established, each
matching-parity subcritical moment vanishes by the proved half-sum identity.
The hypothesis is the exact bridge still needed from interval integration. -/
theorem matching_moment_zero_of_trapezoid_bridge
    (m k : ℕ) (hk : k < m)
    (_hparity : Even (k + 1) ↔ Even (m + 1))
    (hbridge : moment (zeroCandidate m) k =
      TwelveSeats.MomentHalfSum.trapezoid (m+1) (k+1) /
        ((k+1:ℝ) * 2^(k+1))) :
    moment (zeroCandidate m) k = 0 := by
  have hsub : k+1 < m+1 := by omega
  have hzero := TwelveSeats.MomentHalfSum.trapezoid_zero
    (n := m+1) (s := k+1) (by omega) hsub
  rw [hbridge, hzero]
  simp

/-- Under the critical interval-to-trapezoid bridge, the finite-sum endpoint
identity gives the claimed objective value. -/
theorem objective_of_trapezoid_bridge
    (m : ℕ) (hm : 1 ≤ m)
    (hbridge : moment (zeroCandidate m) m =
      TwelveSeats.MomentHalfSum.trapezoid (m+1) (m+1) /
        ((m+1:ℝ) * 2^(m+1))) :
    moment (zeroCandidate m) m = 2 ^ (1 - (m : ℤ)) := by
  have hend := TwelveSeats.MomentHalfSum.trapezoid_endpoint
    (n := m+1) (by omega)
  rw [hbridge, hend]
  have hp : (2:ℝ) ^ (1 - (m:ℤ)) = 2 / 2^m := by
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  rw [hp]
  field_simp
  norm_num
  ring



/-- Strict sign of the first-order zero-threshold candidate on the positive
half-interval (the single open Chebyshev sign cell). -/
theorem first_order_positive_sign (x : ℝ) (hx : 0 < x) :
    zeroCandidate 1 x = 1 := by
  have hres (y : ℝ) :
      TwelveSeats.MomentGeneralDual.residual 1
          (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial 1 0).coeff i) y = y := by
    rw [TwelveSeats.MomentChebyshevBridge.chebyshev_residual_eval 1 0 y (by omega)]
    simp [TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial]
  change TwelveSeats.MomentGeneralDual.threshold 1
      (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial 1 0).coeff i)
      (2 * 0 / (2:ℝ)^1) x = 1
  rw [TwelveSeats.MomentGeneralDual.threshold, hres]
  norm_num [hx]

/-- Strict sign of the first-order zero-threshold candidate on the negative
half-interval. -/
theorem first_order_negative_sign (x : ℝ) (hx : x < 0) :
    zeroCandidate 1 x = -1 := by
  have hres (y : ℝ) :
      TwelveSeats.MomentGeneralDual.residual 1
          (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial 1 0).coeff i) y = y := by
    rw [TwelveSeats.MomentChebyshevBridge.chebyshev_residual_eval 1 0 y (by omega)]
    simp [TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial]
  change TwelveSeats.MomentGeneralDual.threshold 1
      (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial 1 0).coeff i)
      (2 * 0 / (2:ℝ)^1) x = -1
  rw [TwelveSeats.MomentGeneralDual.threshold, hres]
  norm_num [hx]
  linarith



/-- Strict alternating sign of `U_m(cos θ)`, assuming θ lies in the j-th
open sine cell. This isolates the trigonometric core of the interval-sign
argument; relating arbitrary x in a cosine cell to this θ remains separate. -/
theorem chebyshev_U_angle_sign (m j : ℕ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hleft : (j:ℝ) * Real.pi < (m+1:ℝ) * θ)
    (hright : (m+1:ℝ) * θ < ((j+1:ℕ):ℝ) * Real.pi) :
    0 < (-1:ℝ)^j *
      (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval (Real.cos θ) := by
  let u := (m+1:ℝ) * θ - (j:ℝ) * Real.pi
  have hu0 : 0 < u := by dsimp [u]; linarith
  have huπ : u < Real.pi := by
    dsimp [u]
    have hjcast : ((j+1:ℕ):ℝ) = (j:ℝ)+1 := by norm_num
    rw [hjcast] at hright
    linarith
  have hsinU : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 huπ
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin : Real.sin ((m+1:ℝ)*θ) = (-1:ℝ)^j * Real.sin u := by
    have heq : (m+1:ℝ)*θ = u + (j:ℝ)*Real.pi := by
      dsimp [u]
      ring
    rw [heq, Real.sin_add_nat_mul_pi]
  have hU := Polynomial.Chebyshev.U_real_cos θ (m:ℤ)
  have hncast : ((m:ℤ)+1) = (m+1:ℝ) := by push_cast; ring
  rw [hncast] at hU
  have hpow : ((-1:ℝ)^j) * ((-1:ℝ)^j) = 1 := by
    rw [← pow_add]
    norm_num
  have hprod :
      (((-1:ℝ)^j *
        (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval (Real.cos θ)) * Real.sin θ) =
          Real.sin u := by
    rw [mul_assoc, hU, hsin]
    rw [← mul_assoc, hpow]
    ring
  rw [← hprod] at hsinU
  nlinarith













end TwelveSeats.MomentFullMassProof

-- Source: MomentCandidateAngleSign.lean

/-! Identification of the zero-threshold candidate on a specified angular
sign cell. Conversion from cosine intervals to angle cells is separate. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentCandidateAngleSign
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentAllOrderProof
  TwelveSeats.MomentFullMassProof TwelveSeats.MomentChebyshevBridge

theorem zero_candidate_sign_on_angle (m j : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hleft : (j:ℝ) * Real.pi < (m+1:ℝ) * θ)
    (hright : (m+1:ℝ) * θ < ((j+1:ℕ):ℝ) * Real.pi) :
    candidate m 0 (Real.cos θ) = (-1:ℝ)^j := by
  let residualValue := residual m (fun i => -(chebyshevPolynomial m 0).coeff i) (Real.cos θ)
  have hres : residualValue = ((2:ℝ)^m)⁻¹ *
      (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval (Real.cos θ) := by
    dsimp [residualValue]
    rw [chebyshev_residual_eval m 0 (Real.cos θ) hm]
    simp [chebyshevPolynomial]
  have hU := chebyshev_U_angle_sign m j θ hθ0 hθπ hleft hright
  have hscale : 0 < ((2:ℝ)^m)⁻¹ := by positivity
  have hpositive : 0 < (-1:ℝ)^j * residualValue := by
    rw [hres]
    have hp := mul_pos hscale hU
    nlinarith
  have hc : candidate m 0 (Real.cos θ) =
      (if 0 < residualValue then 1 else if residualValue < 0 then -1 else 0) := by
    change threshold m (fun i => -(chebyshevPolynomial m 0).coeff i)
      (2*0/(2:ℝ)^m) (Real.cos θ) = _
    simp [threshold, residualValue]
  rw [hc]
  rcases neg_one_pow_eq_or ℝ j with hpos | hneg
  · rw [hpos] at hpositive ⊢
    simp at hpositive
    simp [hpositive]
  · rw [hneg] at hpositive ⊢
    simp at hpositive
    simp [hpositive, not_lt_of_ge (le_of_lt hpositive)]

end TwelveSeats.MomentCandidateAngleSign
end

-- Source: MomentCandidateCellSign.lean

/-! The zero-threshold Chebyshev candidate has its alternating sign on every
open cosine partition cell. -/
noncomputable section
namespace TwelveSeats.MomentCandidateCellSign

open TwelveSeats.MomentAllOrderProof
  TwelveSeats.MomentIntervalBridge

 theorem zero_candidate_sign_on_cell
    (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j < m+1) (x : ℝ)
    (hx : x ∈ Set.uIoo (partitionPoint (m+1) j)
      (partitionPoint (m+1) (j+1))) :
    candidate m 0 x = (-1:ℝ)^j := by
  obtain ⟨hxrange, hθ0, hθπ, hleft, hright⟩ :=
    TwelveSeats.MomentCosineCells.arccos_cell (n := m+1) (j := j)
      (by omega) (by omega) x hx
  have hcos : Real.cos (Real.arccos x) = x :=
    Real.cos_arccos hxrange.1 hxrange.2
  have hleft' : (j:ℝ) * Real.pi < (m+1:ℝ) * Real.arccos x := by
    simpa only [Nat.cast_add, Nat.cast_one] using hleft
  have hright' : (m+1:ℝ) * Real.arccos x < ((j+1:ℕ):ℝ) * Real.pi := by
    simpa only [Nat.cast_add, Nat.cast_one] using hright
  rw [← hcos]
  exact TwelveSeats.MomentCandidateAngleSign.zero_candidate_sign_on_angle
    m j hm (Real.arccos x) hθ0 hθπ hleft' hright'



end TwelveSeats.MomentCandidateCellSign
end

-- Source: MomentFullBudgetEndpoint.lean

/-! The full-budget endpoint follows for every positive order once the
Chebyshev candidate's cosine-cell signs are identified. -/
noncomputable section
namespace TwelveSeats.MomentFullBudgetEndpoint

open TwelveSeats.MomentGeneralDual TwelveSeats.MomentAllOrderProof
  TwelveSeats.MomentIntervalBridge TwelveSeats.MomentHalfSum

private theorem candidate_cells (m : ℕ) (hm : 1 ≤ m) :
    ∀ j < m+1, ∀ x ∈ Set.uIoo (partitionPoint (m+1) j)
      (partitionPoint (m+1) (j+1)), candidate m 0 x = (-1:ℝ)^j := by
  intro j hj x hx
  exact TwelveSeats.MomentCandidateCellSign.zero_candidate_sign_on_cell
    m hm j hj x hx

/-- Every lower moment of the zero-threshold candidate vanishes. -/
theorem zero_candidate_lower_moments (m : ℕ) (hm : 1 ≤ m) :
    ∀ k < m, moment (candidate m 0) k = 0 := by
  intro k hk
  rw [TwelveSeats.MomentIntervalBridge.piecewise_moment_trapezoid
    (n := m+1) (by omega) k (candidate m 0) (candidate_cells m hm)]
  rw [TwelveSeats.MomentHalfSum.trapezoid_zero (by omega) (by omega)]
  simp

/-- The objective moment of the full-budget candidate has the claimed exact
value. -/
theorem zero_candidate_objective (m : ℕ) (hm : 1 ≤ m) :
    moment (candidate m 0) m = 2 ^ (1 - (m : ℤ)) := by
  rw [TwelveSeats.MomentIntervalBridge.piecewise_moment_trapezoid
    (n := m+1) (by omega) m (candidate m 0) (candidate_cells m hm),
    TwelveSeats.MomentHalfSum.trapezoid_endpoint (by omega)]
  have hp : (2:ℝ) ^ (1 - (m:ℤ)) = 2 / 2^m := by
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  rw [hp, pow_succ]
  have hm0 : (m:ℝ)+1 ≠ 0 := by positivity
  have hp0 : (2:ℝ)^m ≠ 0 := by positivity
  push_cast
  field_simp
  <;> ring


 theorem zero_candidate_optimal (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (hf : FeasibleBudget m 2 f) :
    |moment f m| ≤ 2 ^ (1 - (m : ℤ)) := by
  exact TwelveSeats.MomentFullBudgetFromSigns.full_budget_optimal_of_sign_cells
    m hm
    (by
      intro j hj x hx
      exact TwelveSeats.MomentCandidateCellSign.zero_candidate_sign_on_cell
        m hm j hj x hx)
    f hf

/-- The zero-threshold candidate is feasible for the full budget. -/
theorem zero_candidate_feasible (m : ℕ) (hm : 1 ≤ m) :
    FeasibleBudget m 2 (candidate m 0) := by
  refine ⟨?_, ?_, zero_candidate_lower_moments m hm, ?_⟩
  · intro x hx
    change |threshold m
      (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial m 0).coeff i)
      (2*0/(2:ℝ)^m) x| ≤ 1
    exact threshold_bound _ _ _ _
  · exact le_of_eq (TwelveSeats.MomentFullMassProof.full_mass m hm)
  · change IntervalIntegrable (threshold m
      (fun i => -(TwelveSeats.MomentChebyshevBridge.chebyshevPolynomial m 0).coeff i)
      (2*0/(2:ℝ)^m)) MeasureTheory.volume (-1) 1
    exact threshold_integrable _ _ _

/-- The bound is attained, not merely an upper bound. -/
theorem full_budget_sharp (m : ℕ) (hm : 1 ≤ m) :
    FeasibleBudget m 2 (candidate m 0) ∧
    |moment (candidate m 0) m| = 2 ^ (1 - (m : ℤ)) ∧
    ∀ f, FeasibleBudget m 2 f → |moment f m| ≤ 2 ^ (1 - (m : ℤ)) := by
  refine ⟨zero_candidate_feasible m hm, ?_, zero_candidate_optimal m hm⟩
  rw [zero_candidate_objective m hm, abs_of_nonneg]
  exact le_of_lt (zpow_pos (by norm_num : (0:ℝ) < 2) _)



end TwelveSeats.MomentFullBudgetEndpoint
end

-- Source: MomentOrderOne.lean

/-! The first-order full-budget instance of the all-order candidate. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentOrderOne
open MeasureTheory TwelveSeats.MomentGeneralDual

def candidate (κ : ℝ) : ℝ → ℝ := threshold 1 (fun _ => 0) κ
private def box (u v : ℝ) := (Set.Ioc u v).indicator (fun _ => (1:ℝ))
private def band (κ x : ℝ) := box κ 1 x - box (-1) (-κ) x

private theorem candidate_one (κ x : ℝ) :
    candidate κ x = if κ < x then 1 else if x < -κ then -1 else 0 := by
  simp [candidate, threshold, TwelveSeats.MomentGeneralDual.residual]

private theorem candidate_odd (κ x : ℝ) (hk : 0 ≤ κ) :
    candidate κ (-x) = -candidate κ x := by
  rw [candidate_one, candidate_one]
  split_ifs <;> norm_num <;> linarith

private theorem candidate_zero_moment (κ : ℝ) (hk : 0 ≤ κ) :
    moment (candidate κ) 0 = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := (1:ℝ))
    (fun x => candidate κ x)
  simp only [neg_neg] at h
  simp_rw [candidate_odd κ _ hk, intervalIntegral.integral_neg] at h
  unfold moment
  simp only [pow_zero, one_mul]
  linarith

private theorem band_match (κ x : ℝ) (hk : 0 ≤ κ) (_hk1 : κ ≤ 1)
    (hx : x ∈ Set.Ioc (-1:ℝ) 1) (hne : x ≠ -κ) :
    candidate κ x = band κ x := by
  rw [candidate_one]
  unfold band box
  simp only [Set.indicator, Set.mem_Ioc]
  rcases hx with ⟨hl, hu⟩
  rcases lt_or_gt_of_ne hne with hn | hn <;>
    split_ifs <;> norm_num at * <;> (try simp_all) <;> linarith

private theorem band_abs (κ x : ℝ) (hk : 0 ≤ κ) (_hk1 : κ ≤ 1) :
    |band κ x| = box κ 1 x + box (-1) (-κ) x := by
  unfold band box
  simp only [Set.indicator, Set.mem_Ioc]
  split_ifs <;> norm_num at * <;> linarith

private theorem candidate_band_integral (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1)
    (g : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..1, g x * candidate κ x) =
      ∫ x in (-1:ℝ)..1, g x * band κ x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-κ)] with x hne hx
  have hxi : x ∈ Set.Ioc (-1:ℝ) 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx
  rw [band_match κ x hk hk1 hxi hne]

private theorem candidate_abs_integral (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    mass (candidate κ) = ∫ x in (-1:ℝ)..1, |band κ x| := by
  unfold mass
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-κ)] with x hne hx
  have hxi : x ∈ Set.Ioc (-1:ℝ) 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx
  rw [band_match κ x hk hk1 hxi hne]

private theorem boxInt (u v : ℝ) : IntervalIntegrable (box u v) volume (-1) 1 :=
  intervalIntegrable_iff.mpr ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
private theorem pw {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun x => x^k*f x) volume (-1) 1 :=
  hf.continuousOn_mul (by fun_prop)
private theorem integral_linear (u v : ℝ) :
    (∫ x in u..v, x) = (v^2-u^2)/2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := u) (b := v)
    (fun x : ℝ => x) (u+v)
  have hu : u+v-v = u := by ring
  have hv : u+v-u = v := by ring
  simp only [hu, hv] at h
  have hs := intervalIntegral.integral_sub (μ := volume) (f := fun _ : ℝ => u+v)
    (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable u v)
  rw [intervalIntegral.integral_const] at hs
  simp only [smul_eq_mul] at hs
  rw [hs] at h
  nlinarith

private theorem integrateBox0 {u v : ℝ} (hl : -1 ≤ u) (hu : u ≤ v) (hr : v ≤ 1) :
    (∫ x in (-1:ℝ)..1, box u v x) = v-u := by
  have sub := Set.Ioc_subset_Ioc hl hr
  unfold box
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left sub, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_const]
  simp [smul_eq_mul]

private theorem integrateBox1 {u v : ℝ} (hl : -1 ≤ u) (hu : u ≤ v) (hr : v ≤ 1) :
    (∫ x in (-1:ℝ)..1, x * box u v x) = (v^2-u^2)/2 := by
  have h : (fun x => x * box u v x) = (Set.Ioc u v).indicator (fun x => x) := by
    funext x; by_cases e : x ∈ Set.Ioc u v <;> simp [box,e]
  have sub := Set.Ioc_subset_Ioc hl hr
  rw [h, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left sub, ← intervalIntegral.integral_of_le hu, integral_linear]

theorem candidate_mass (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    mass (candidate κ) = 2*(1-κ) := by
  rw [candidate_abs_integral κ hk hk1]
  have hfun : (fun x => |band κ x|) = (fun x => box κ 1 x + box (-1) (-κ) x) :=
    funext (fun x => band_abs κ x hk hk1)
  rw [hfun, intervalIntegral.integral_add (boxInt _ _) (boxInt _ _)]
  have h1 := integrateBox0 (show -1 ≤ κ by linarith) hk1 le_rfl
  have h2 := integrateBox0 (show (-1:ℝ) ≤ -1 by rfl) (show -1 ≤ -κ by linarith)
    (show -κ ≤ 1 by linarith)
  norm_num at h1 h2
  rw [h1,h2]
  ring

theorem candidate_first_moment (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    moment (candidate κ) 1 = 1-κ^2 := by
  unfold moment
  rw [candidate_band_integral κ hk hk1 (fun x => x^1)]
  simp only [band, mul_sub]
  rw [intervalIntegral.integral_sub (pw (boxInt _ _) 1) (pw (boxInt _ _) 1)]
  have h1 := integrateBox1 (show -1 ≤ κ by linarith) hk1 le_rfl
  have h2 := integrateBox1 (show (-1:ℝ) ≤ -1 by rfl) (show -1 ≤ -κ by linarith)
    (show -κ ≤ 1 by linarith)
  norm_num at h1 h2
  simp only [pow_one]
  rw [h1,h2]
  ring

/-- Exact first-moment optimum under a total-variation budget, with attainment.
The all-order theorem is not asserted here. -/
theorem first_order_full_budget (T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 2) :
    ∃ z : ℝ → ℝ, Feasible 1 T z ∧ moment z 1 = T-T^2/4 ∧
      ∀ f, FeasibleBudget 1 T f → |moment f 1| ≤ moment z 1 := by
  let κ := 1-T/2
  have hk : 0 ≤ κ := by dsimp [κ]; linarith
  have hk1 : κ ≤ 1 := by dsimp [κ]; linarith
  have hm : mass (candidate κ) = T := by
    rw [candidate_mass κ hk hk1]
    dsimp [κ]; ring
  have hz : Feasible 1 T (candidate κ) := by
    apply threshold_feasible_of_mass_moments
    · exact hm
    · intro k hk'
      have k0 : k = 0 := by omega
      subst k
      exact candidate_zero_moment κ hk
  refine ⟨candidate κ, hz, ?_, ?_⟩
  · rw [candidate_first_moment κ hk hk1]
    dsimp [κ]; ring
  · intro f hf
    exact feasible_threshold_budget_is_optimal 1 (fun _ => 0) κ T hk hz f hf

end TwelveSeats.MomentOrderOne

-- Source: MomentOrderOneBridge.lean

/-! The general Chebyshev candidate at order one is the previously verified
linear threshold, for all budget parameters. -/
noncomputable section
namespace TwelveSeats.MomentOrderOneBridge
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevBridge
  TwelveSeats.MomentChebyshevParity

theorem one_candidate_eq_threshold (κ : ℝ) :
    candidate 1 κ = threshold 1 (fun _ => 0) κ := by
  have hp : chebyshevPolynomial 1 κ = Polynomial.X := by
    unfold chebyshevPolynomial
    norm_num [Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_neg_one]
    rw [show (2 : Polynomial ℝ) = Polynomial.C (2:ℝ) by exact (map_ofNat Polynomial.C 2).symm,
      ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  unfold candidate
  rw [hp]
  have hcoef : (fun i : Fin 1 => -(Polynomial.X : Polynomial ℝ).coeff i) = (fun _ => 0) := by
    funext i
    simp
  rw [hcoef]
  norm_num

theorem one_candidate_mass (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    mass (candidate 1 κ) = 2*(1-κ) := by
  have h := TwelveSeats.MomentOrderOne.candidate_mass κ hκ0 hκ1
  change mass (threshold 1 (fun _ => 0) κ) = 2*(1-κ) at h
  rw [one_candidate_eq_threshold]
  exact h

theorem one_candidate_lower_moments (κ : ℝ) (hκ0 : 0 ≤ κ) :
    ∀ r < 1, moment (candidate 1 κ) r = 0 := by
  intro r hr
  have hr0 : r = 0 := by omega
  subst r
  exact TwelveSeats.MomentChebyshevParity.even_moment_of_odd_order
    1 0 (by omega) (by norm_num) (by norm_num) κ hκ0

end TwelveSeats.MomentOrderOneBridge
end

-- Source: MomentClosedAllValues.lean

/-! Closed objective values for every order and every normalized budget. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentClosedAllValues
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentClosedInterior

theorem candidate_closed_objective (m : ℕ) (κ : ℝ) (hm : 1 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    moment (candidate m κ) m = (2:ℝ)^(1-(m:ℤ))*(1-κ^2) := by
  by_cases hm1 : m = 1
  · subst m
    have hfirst := TwelveSeats.MomentOrderOne.candidate_first_moment κ hκ0 hκ1
    change moment (threshold 1 (fun _ => 0) κ) 1 = _ at hfirst
    rw [TwelveSeats.MomentOrderOneBridge.one_candidate_eq_threshold, hfirst]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    by_cases hk0 : κ = 0
    · subst κ
      change moment (TwelveSeats.MomentAllOrderProof.candidate m 0) m = _
      rw [TwelveSeats.MomentFullBudgetEndpoint.zero_candidate_objective m hm]
      ring
    · by_cases hk1 : κ = 1
      · subst κ
        change moment (TwelveSeats.MomentAllOrderProof.candidate m 1) m = _
        rw [TwelveSeats.MomentAllOrderProof.one_parameter_moment_zero m m hm]
        ring
      · exact interior_candidate_closed_objective m κ hm2 (lt_of_le_of_ne hκ0 (Ne.symm hk0))
          (lt_of_le_of_ne hκ1 hk1)

end TwelveSeats.MomentClosedAllValues
end

-- Source: MomentThreeIntervalIntegral.lean

/-! Integrate an indicator that is active on the two outer parts of an
interval. Values at the two cut points do not affect the integral. -/
noncomputable section
namespace TwelveSeats.MomentThreeIntervalIntegral
open MeasureTheory

theorem integral_outer_intervals (f : ℝ → ℝ) (l a b u : ℝ)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u)
    (h₁ : ∀ x ∈ Set.Ioo l a, f x = 1)
    (h₂ : ∀ x ∈ Set.Ioo a b, f x = 0)
    (h₃ : ∀ x ∈ Set.Ioo b u, f x = 1) :
    IntervalIntegrable f volume l u ∧
      (∫ x in l..u, f x) = (a-l)+(u-b) := by
  have heq₁ : Set.EqOn (fun _ : ℝ => (1:ℝ)) f (Set.uIoo l a) := by
    rw [Set.uIoo_of_le hla]
    intro x hx
    exact (h₁ x hx).symm
  have heq₂ : Set.EqOn (fun _ : ℝ => (0:ℝ)) f (Set.uIoo a b) := by
    rw [Set.uIoo_of_le hab]
    intro x hx
    exact (h₂ x hx).symm
  have heq₃ : Set.EqOn (fun _ : ℝ => (1:ℝ)) f (Set.uIoo b u) := by
    rw [Set.uIoo_of_le hbu]
    intro x hx
    exact (h₃ x hx).symm
  have hi₁ : IntervalIntegrable f volume l a :=
    ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable _ _).congr_uIoo heq₁
  have hi₂ : IntervalIntegrable f volume a b :=
    ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).intervalIntegrable _ _).congr_uIoo heq₂
  have hi₃ : IntervalIntegrable f volume b u :=
    ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable _ _).congr_uIoo heq₃
  have hv₁ : (∫ x in l..a, f x) = a-l := by
    rw [intervalIntegral.integral_congr_uIoo heq₁.symm, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hv₂ : (∫ x in a..b, f x) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo heq₂.symm, intervalIntegral.integral_const]
    simp
  have hv₃ : (∫ x in b..u, f x) = u-b := by
    rw [intervalIntegral.integral_congr_uIoo heq₃.symm, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have h12 := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have h123 := intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃
  refine ⟨(hi₁.trans hi₂).trans hi₃, ?_⟩
  rw [hv₁, hv₂, add_zero] at h12
  rw [← h123, ← h12, hv₃]

end TwelveSeats.MomentThreeIntervalIntegral
end

-- Source: MomentCellMass.lean

/-! Compute the candidate's mass on one mesh cell from its two ordered
threshold crossings. -/
noncomputable section
namespace TwelveSeats.MomentCellMass
open MeasureTheory TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevBridge
  TwelveSeats.MomentChebyshevParity TwelveSeats.MomentJoukowskiRealRoots
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentCellThreshold
  TwelveSeats.MomentThreeIntervalIntegral

private theorem candidate_abs_one (m : ℕ) (κ x : ℝ) (hm : 1 ≤ m) (hκ : 0 ≤ κ)
    (h : 2*κ < |realNumerator m κ x|) : |candidate m κ x| = 1 := by
  obtain ⟨hd, hmonic⟩ := chebyshev_monic m κ hm
  have hs := chebyshev_support m κ x hκ hd hmonic
  have h' : 2*κ < |chebyshevNumerator m κ x| := h
  have hne : candidate m κ x ≠ 0 := hs.mpr h'
  unfold candidate threshold at hne ⊢
  split_ifs at hne ⊢ <;> norm_num at *

private theorem candidate_abs_zero (m : ℕ) (κ x : ℝ) (hm : 1 ≤ m) (hκ : 0 ≤ κ)
    (h : |realNumerator m κ x| < 2*κ) : |candidate m κ x| = 0 := by
  obtain ⟨hd, hmonic⟩ := chebyshev_monic m κ hm
  have hs := chebyshev_support m κ x hκ hd hmonic
  have hnot : ¬ (2*κ < |chebyshevNumerator m κ x|) := by
    change ¬ (2*κ < |realNumerator m κ x|)
    linarith
  have hz : candidate m κ x = 0 := not_ne_iff.mp (fun hne => hnot (hs.mp hne))
  rw [hz]
  norm_num

theorem cell_candidate_mass (m j : ℕ) (κ a b : ℝ)
    (hm : 2 ≤ m) (hj : j < m) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ha : a ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j))
    (hb : b ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j)) (hab : a < b)
    (haval : realNumerator m κ a = -((-1:ℝ)^j)*2*κ)
    (hbval : realNumerator m κ b = ((-1:ℝ)^j)*2*κ) :
    IntervalIntegrable (fun x => |candidate m κ x|) volume
        (gridPoint m (j+1)) (gridPoint m j) ∧
      (∫ x in (gridPoint m (j+1))..(gridPoint m j), |candidate m κ x|) =
        (a-gridPoint m (j+1))+(gridPoint m j-b) := by
  have hseg := cell_threshold_intervals m j κ a b hm hj hκ0 hκ1 ha hb haval hbval
  apply integral_outer_intervals (fun x => |candidate m κ x|)
    (gridPoint m (j+1)) a b (gridPoint m j) ha.1.le hab.le hb.2.le
  · intro x hx
    have hxcell : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
      ⟨hx.1, lt_trans hx.2 (lt_trans hab hb.2)⟩
    exact candidate_abs_one m κ x (by omega) hκ0.le ((hseg x hxcell).1 hx.2)
  · intro x hx
    have hxcell : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
      ⟨lt_trans ha.1 hx.1, lt_trans hx.2 hb.2⟩
    exact candidate_abs_zero m κ x (by omega) hκ0.le ((hseg x hxcell).2.1 hx.1 hx.2)
  · intro x hx
    have hxcell : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
      ⟨lt_trans (lt_trans ha.1 hab) hx.1, hx.2⟩
    exact candidate_abs_one m κ x (by omega) hκ0.le ((hseg x hxcell).2.2 hx.1)

end TwelveSeats.MomentCellMass
end

-- Source: MomentInteriorMass.lean

/-! The interior-parameter candidate uses exactly the claimed support
budget. Lower moment equations and objective value are separate obligations. -/
noncomputable section
namespace TwelveSeats.MomentInteriorMass
open MeasureTheory TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentCosineCells TwelveSeats.MomentMeshReflect
  TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentInteriorKappaRoots
  TwelveSeats.MomentCrossingPairs TwelveSeats.MomentCellMass

theorem candidate_mass_interior (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) : mass (candidate m κ) = 2*(1-κ) := by
  classical
  obtain ⟨upper, hpairs, hsumA, hsumB⟩ := ordered_crossing_pairs m κ hm hκ0 hκ1
  let a : ℕ → ℝ := fun j => if h : j < m then (upper ⟨j,h⟩).re else 0
  let b : ℕ → ℝ := fun j => if h : j < m then -(upper (Fin.rev ⟨j,h⟩)).re else 0
  let f : ℝ → ℝ := fun x => |candidate m κ x|
  have haSum : (∑ j ∈ Finset.range m, a j) = -κ := by
    rw [← Fin.sum_univ_eq_sum_range a m]
    simpa [a] using hsumA
  have hbSum : (∑ j ∈ Finset.range m, b j) = κ := by
    rw [← Fin.sum_univ_eq_sum_range b m]
    simpa [b] using hsumB
  have hcell (j : ℕ) (hj : j < m) :
      IntervalIntegrable f volume (gridPoint m (j+1)) (gridPoint m j) ∧
      (∫ x in (gridPoint m (j+1))..(gridPoint m j), f x) =
        (a j-gridPoint m (j+1))+(gridPoint m j-b j) := by
    let i : Fin m := ⟨j,hj⟩
    obtain ⟨ha, hb, hab, haval, hbval⟩ := hpairs i
    change (upper i).re ∈ Set.uIoo (gridPoint m j) (gridPoint m (j+1)) at ha
    change (-(upper i.rev).re) ∈ Set.uIoo (gridPoint m j) (gridPoint m (j+1)) at hb
    rw [Set.uIoo_of_ge (gridPoint_succ_lt (by omega) hj).le] at ha hb
    have h := cell_candidate_mass m j κ (upper i).re (-(upper i.rev).re)
      hm hj hκ0 hκ1 ha hb hab haval hbval
    simpa [a, b, f, hj, i] using h
  have hlocal (j : ℕ) (hj : j < m) :
      IntervalIntegrable f volume (gridPoint m j) (gridPoint m (j+1)) := (hcell j hj).1.symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := gridPoint m) (n := m) hlocal
  have hzero : gridPoint m 0 = 1 := by simp [gridPoint, gridAngle]
  have hlast : gridPoint m m = -1 := by
    have h := partition_reflect m 0 (by omega) (by omega)
    simpa [partitionPoint, TwelveSeats.MomentCosineSums.angle, gridPoint, gridAngle] using h
  rw [hzero, hlast] at hsum
  have hpieces :
      (∑ j ∈ Finset.range m, ∫ x in (gridPoint m j)..(gridPoint m (j+1)), f x) =
      -(∑ j ∈ Finset.range m, ((a j-gridPoint m (j+1))+(gridPoint m j-b j))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_symm]
    rw [(hcell j (Finset.mem_range.mp hj)).2]
  have htel := Finset.sum_range_sub (gridPoint m) m
  rw [hzero, hlast, Finset.sum_sub_distrib] at htel
  have hpiecesSum :
      (∑ j ∈ Finset.range m, ((a j-gridPoint m (j+1))+(gridPoint m j-b j))) = 2-2*κ := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      haSum, hbSum]
    linarith
  unfold mass
  change (∫ x in (-1:ℝ)..1, f x) = 2*(1-κ)
  rw [intervalIntegral.integral_symm, ← hsum, hpieces, hpiecesSum]
  ring

end TwelveSeats.MomentInteriorMass
end

-- Source: MomentAllBudgetMass.lean

/-! Exact candidate mass for all parameters in [0,1] and order at least two.
The higher moment identities and global optimum remain separate. -/
noncomputable section
namespace TwelveSeats.MomentAllBudgetMass
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentInteriorMass

theorem candidate_mass_all_budget (m : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : mass (candidate m κ) = 2*(1-κ) := by
  rcases eq_or_lt_of_le hκ0 with hzero | hpos
  · subst κ
    have h := TwelveSeats.MomentAllOrderProof.zero_parameter_mass m (by omega)
    change mass (candidate m 0) = 2 at h
    simpa using h
  · rcases eq_or_lt_of_le hκ1 with hone | hlt
    · subst κ
      have h := TwelveSeats.MomentAllOrderProof.one_parameter_mass_zero m (by omega)
      change mass (candidate m 1) = 0 at h
      simpa using h
    · exact candidate_mass_interior m κ hm hpos hlt

end TwelveSeats.MomentAllBudgetMass
end

-- Source: MomentInteriorLowerMoments.lean

/-! The exact interior candidate has every lower moment equal to zero. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentInteriorLowerMoments
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentInteriorMomentFormula TwelveSeats.MomentAlternatingRootSum

theorem candidate_interior_lower_moment (m r : ℕ) (κ : ℝ) (hm : 2 ≤ m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr : r < m) :
    moment (candidate m κ) r = 0 := by
  obtain ⟨upper, hs, hformula⟩ := candidate_interior_moment_formula m r κ hm hκ0 hκ1
  rcases neg_one_pow_eq_or ℝ (m+(r+1)) with heven | hodd
  · rw [heven] at hformula
    simpa using hformula
  · have hle : r+1 ≤ m-1 := by
      by_contra hnot
      have hrm : r+1 = m := by omega
      have hsq : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by
        rw [← pow_add]
        norm_num
      have htotal : (-1:ℝ)^(m+(r+1)) = 1 := by
        rw [hrm, pow_add, hsq]
      rw [htotal] at hodd
      norm_num at hodd
    have hsum := alternating_crossing_odd_total m κ (r+1) hm hκ0.le hκ1 hle hodd upper hs
    rw [hsum] at hformula
    simpa using hformula

end TwelveSeats.MomentInteriorLowerMoments
end

-- Source: MomentAllBudgetFeasible.lean

/-! The Chebyshev threshold candidate is feasible for every positive order
and every normalized budget in [0,2]. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentAllBudgetFeasible
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentAllBudgetMass
  TwelveSeats.MomentInteriorLowerMoments TwelveSeats.MomentFullBudgetEndpoint
  TwelveSeats.MomentOrderOneBridge

theorem candidate_all_budget_lower_moments (m : ℕ) (κ : ℝ) (hm : 1 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∀ r < m, moment (candidate m κ) r = 0 := by
  by_cases hm1 : m = 1
  · subst m
    exact one_candidate_lower_moments κ hκ0
  · have hm2 : 2 ≤ m := by omega
    by_cases hk0 : κ = 0
    · subst κ
      exact zero_candidate_lower_moments m hm
    · by_cases hk1 : κ = 1
      · subst κ
        intro r hr
        exact TwelveSeats.MomentAllOrderProof.one_parameter_moment_zero m r hm
      · intro r hr
        exact candidate_interior_lower_moment m r κ hm2 (lt_of_le_of_ne hκ0 (Ne.symm hk0))
          (lt_of_le_of_ne hκ1 hk1) hr

theorem candidate_all_budget_mass (m : ℕ) (κ : ℝ) (hm : 1 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    mass (candidate m κ) = 2*(1-κ) := by
  by_cases hm1 : m = 1
  · subst m
    exact one_candidate_mass κ hκ0 hκ1
  · exact candidate_mass_all_budget m κ (by omega) hκ0 hκ1

theorem candidate_all_budget_feasible (m : ℕ) (κ : ℝ) (hm : 1 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Feasible m (2*(1-κ)) (candidate m κ) := by
  have hmass := candidate_all_budget_mass m κ hm hκ0 hκ1
  have hmom := candidate_all_budget_lower_moments m κ hm hκ0 hκ1
  exact threshold_feasible_of_mass_moments m
    (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/2^m) (2*(1-κ)) hmass hmom

end TwelveSeats.MomentAllBudgetFeasible
end

-- Source: MomentClosedObjective.lean

/-! Full all-order normalized continuous-moment optimum, with an attainable
candidate and the explicit quadratic objective for every feasible budget.
This is a continuous auxiliary model, not a general CNF or IPS theorem. -/
set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentClosedObjective
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevParity
  TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentAllBudgetFeasible
  TwelveSeats.MomentClosedAllValues

theorem exact_all_order_budget_optimum (m : ℕ) (κ : ℝ) (hm : 1 ≤ m)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Feasible m (2*(1-κ)) (candidate m κ) ∧
    moment (candidate m κ) m = (2:ℝ)^(1-(m:ℤ))*(1-κ^2) ∧
    (∀ f, FeasibleBudget m (2*(1-κ)) f →
      |moment f m| ≤ (2:ℝ)^(1-(m:ℤ))*(1-κ^2)) := by
  have hfeas := candidate_all_budget_feasible m κ hm hκ0 hκ1
  have hvalue := candidate_closed_objective m κ hm hκ0 hκ1
  refine ⟨hfeas, hvalue, ?_⟩
  intro f hf
  have h := feasible_chebyshev_budget_is_optimal m κ (2*(1-κ)) hκ0 hfeas f hf
  change |moment f m| ≤ moment (candidate m κ) m at h
  rwa [hvalue] at h

end TwelveSeats.MomentClosedObjective
end

theorem solution (m : ℕ) (hm : 1 ≤ m) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : P06AllBudget.Sharp m κ := by
  obtain ⟨hf, hv, hb⟩ := TwelveSeats.MomentClosedObjective.exact_all_order_budget_optimum m κ hm hκ0 hκ1
  refine ⟨⟨TwelveSeats.MomentChebyshevParity.candidate m κ, ?_, hv⟩, ?_⟩
  · exact ⟨hf.1, le_of_eq hf.2.1, hf.2.2⟩
  · exact hb

#print axioms solution
