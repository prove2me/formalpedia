-- Prove2me | solution 1 for BrownOzawa.tendsto_quasicentral_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:16:10.897179+00:00
-- url     : https://prove2.me/submissions/cc82dfc5-6e02-4182-b4f9-51e82c119d2b

import Definitions.hex_c8.hex_f4.Def_BrownOzawa_Quasicentral
import Theorems.hex_52.hex_37.Thm_BrownOzawa_tendsto_cfc_mul_sub_mul_cfc
import Mathlib

/-!
# Quasicentral approximate units and approximate decompositions (Brown–Ozawa, Proposition 1.2.2)

Let `A` be a unital C⋆-algebra and `(eᵢ)` a net of positive contractions which is asymptotically
central: `‖eᵢ x - x eᵢ‖ → 0` for every `x ∈ A`. If `a, b ∈ A` and `(a - b) eᵢ → a - b` (which holds
when `a - b` lies in an ideal `I` and `(eᵢ) ⊆ I` is an approximate unit for `I`), then

  `‖a - ((1 - eᵢ)^{1/2} b (1 - eᵢ)^{1/2} + eᵢ^{1/2} a eᵢ^{1/2})‖ → 0`.

This is `BrownOzawa.tendsto_quasicentral_decomposition`. The main step, as in the book, is that
`‖f(eᵢ) x - x f(eᵢ)‖ → 0` for every continuous `f` on `[0, 1]`
(`BrownOzawa.tendsto_cfc_mul_sub_mul_cfc`), first for polynomials and then by Weierstrass
approximation. The book's second step uses `limᵢ ‖(1 - eᵢ) x‖ = ‖x + I‖`; here it is replaced by
the estimate `‖y (1 - eᵢ)^{1/2}‖² ≤ ‖y - y eᵢ‖ ‖y‖`, so no quotient algebra is needed.

Theorem 1.2.1 (existence of quasicentral approximate units) is not formalised.
-/

open scoped Polynomial
open Filter Topology Polynomial

noncomputable section

namespace BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### Positive contractions -/

lemma spectrum_subset_Icc {e : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) :
    spectrum ℝ e ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg he0 hx, ?_⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · simp [spectrum.of_subsingleton] at hx
  have := spectrum.subset_closedBall_norm (𝕜 := ℝ) e hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  exact (le_abs_self x).trans (this.trans he1)



/-! ### Commutators with functions of `e` -/











/-! ### Square roots -/

lemma cfc_sqrt_mul_self {e : A} (he0 : 0 ≤ e) :
    cfc Real.sqrt e * cfc Real.sqrt e = e := by
  rw [← cfc_mul Real.sqrt Real.sqrt e]
  conv_rhs => rw [← cfc_id' ℝ e]
  refine cfc_congr fun t ht => ?_
  exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg he0 ht)

lemma cfc_sqrt_one_sub_mul_self {e : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) :
    cfc (fun t => √(1 - t)) e * cfc (fun t => √(1 - t)) e = 1 - e := by
  have hspec := spectrum_subset_Icc he0 he1
  rw [← cfc_mul (fun t => √(1 - t)) (fun t => √(1 - t)) e]
  have : 1 - e = cfc (fun t : ℝ => 1 - t) e := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun t => t) e, cfc_const_one ℝ e, cfc_id' ℝ e]
  rw [this]
  refine cfc_congr fun t ht => ?_
  exact Real.mul_self_sqrt (by linarith [(hspec ht).2])

lemma norm_cfc_sqrt_le {e : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) : ‖cfc Real.sqrt e‖ ≤ 1 := by
  have hspec := spectrum_subset_Icc he0 he1
  refine norm_cfc_le zero_le_one fun t ht => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  exact (hspec ht).2

lemma norm_cfc_sqrt_one_sub_le {e : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) :
    ‖cfc (fun t => √(1 - t)) e‖ ≤ 1 := by
  have hspec := spectrum_subset_Icc he0 he1
  refine norm_cfc_le zero_le_one fun t ht => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  linarith [(hspec ht).1]

/-- `‖y (1 - e)^{1/2}‖² ≤ ‖y - y e‖ ‖y‖`. -/
lemma norm_mul_cfc_sqrt_one_sub_sq_le {e : A} (he0 : 0 ≤ e) (he1 : ‖e‖ ≤ 1) (y : A) :
    ‖y * cfc (fun t => √(1 - t)) e‖ ^ 2 ≤ ‖y - y * e‖ * ‖y‖ := by
  set t := cfc (fun t => √(1 - t)) e
  have hts : star t = t := (cfc_predicate (fun t => √(1 - t)) e).star_eq
  rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hts, mul_assoc, ← mul_assoc t,
    cfc_sqrt_one_sub_mul_self he0 he1, ← mul_assoc, mul_sub, mul_one]
  exact (norm_mul_le _ _).trans (by rw [norm_star])

/-! ### Proposition 1.2.2 -/

end BrownOzawa
end

/-!
# Quasicentral approximate units and approximate decompositions (Brown–Ozawa, Proposition 1.2.2)

Let `A` be a unital C⋆-algebra and `(eᵢ)` a net of positive contractions which is asymptotically
central: `‖eᵢ x - x eᵢ‖ → 0` for every `x ∈ A`. If `a, b ∈ A` and `(a - b) eᵢ → a - b` (which holds
when `a - b` lies in an ideal `I` and `(eᵢ) ⊆ I` is an approximate unit for `I`), then

  `‖a - ((1 - eᵢ)^{1/2} b (1 - eᵢ)^{1/2} + eᵢ^{1/2} a eᵢ^{1/2})‖ → 0`.

This is `BrownOzawa.tendsto_quasicentral_decomposition`. The main step, as in the book, is that
`‖f(eᵢ) x - x f(eᵢ)‖ → 0` for every continuous `f` on `[0, 1]`
(`BrownOzawa.tendsto_cfc_mul_sub_mul_cfc`), first for polynomials and then by Weierstrass
approximation. The book's second step uses `limᵢ ‖(1 - eᵢ) x‖ = ‖x + I‖`; here it is replaced by
the estimate `‖y (1 - eᵢ)^{1/2}‖² ≤ ‖y - y eᵢ‖ ‖y‖`, so no quotient algebra is needed.

Theorem 1.2.1 (existence of quasicentral approximate units) is not formalised.
-/

open scoped Polynomial
open Filter Topology Polynomial

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### Positive contractions -/

/-! ### Commutators with functions of `e` -/

/-! ### Square roots -/

/-! ### Proposition 1.2.2 -/
theorem solution {ι : Type*} {l : Filter ι} {e : ι → A}
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, ‖e i‖ ≤ 1)
    (hqc : ∀ x, Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) {a b : A}
    (hab : Tendsto (fun i => (a - b) * e i) l (𝓝 (a - b))) :
    Tendsto (fun i => cfc (fun t => √(1 - t)) (e i) * b * cfc (fun t => √(1 - t)) (e i) +
      cfc Real.sqrt (e i) * a * cfc Real.sqrt (e i)) l (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- the three error terms
  have hT := tendsto_cfc_mul_sub_mul_cfc he0 he1 (hqc a)
    (g := fun t => √(1 - t)) (by fun_prop)
  have hS := tendsto_cfc_mul_sub_mul_cfc he0 he1 (hqc a) (g := Real.sqrt) (by fun_prop)
  have hY : Tendsto (fun i => ‖(a - b) * cfc (fun t => √(1 - t)) (e i)‖) l (𝓝 0) := by
    have h0 : Tendsto (fun i => √(‖(a - b) - (a - b) * e i‖ * ‖a - b‖)) l (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.mp hab).mul_const ‖a - b‖).sqrt
      simpa [norm_sub_rev] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h0
    exact Real.le_sqrt_of_sq_le (norm_mul_cfc_sqrt_one_sub_sq_le (he0 i) (he1 i) (a - b))
  have hT' : Tendsto (fun i => ‖cfc (fun t => √(1 - t)) (e i) * a - a * cfc (fun t => √(1 - t)) (e i)‖) l (𝓝 0) := by
    simpa using hT.norm
  have hS' : Tendsto (fun i => ‖cfc Real.sqrt (e i) * a - a * cfc Real.sqrt (e i)‖) l (𝓝 0) := by
    simpa using hS.norm
  have hsum := (hY.add hT').add hS'
  simp only [add_zero] at hsum
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hsum
  set t := cfc (fun t => √(1 - t)) (e i)
  set s := cfc Real.sqrt (e i)
  have htt := cfc_sqrt_one_sub_mul_self (he0 i) (he1 i)
  have hss := cfc_sqrt_mul_self (he0 i)
  have hid : t * b * t + s * a * s - a =
      -(t * ((a - b) * t)) + (t * a - a * t) * t + (s * a - a * s) * s := by
    have e1 : a * (t * t) + a * (s * s) = a := by rw [htt, hss]; noncomm_ring
    calc t * b * t + s * a * s - a = t * b * t + s * a * s - (a * (t * t) + a * (s * s)) := by
          rw [e1]
      _ = _ := by noncomm_ring
  rw [hid]
  have ht1 := norm_cfc_sqrt_one_sub_le (he0 i) (he1 i)
  have hs1 := norm_cfc_sqrt_le (he0 i) (he1 i)
  calc ‖-(t * ((a - b) * t)) + (t * a - a * t) * t + (s * a - a * s) * s‖
      ≤ ‖t‖ * ‖(a - b) * t‖ + ‖t * a - a * t‖ * ‖t‖ + ‖s * a - a * s‖ * ‖s‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ (norm_mul_le _ _))) (norm_mul_le _ _))
        rw [norm_neg]; exact norm_mul_le _ _
    _ ≤ 1 * ‖(a - b) * t‖ + ‖t * a - a * t‖ * 1 + ‖s * a - a * s‖ * 1 := by gcongr
    _ = _ := by ring
