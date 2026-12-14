-- Prove2me | solution 1 for BrownOzawa.tendsto_cfc_mul_sub_mul_cfc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:13:15.542673+00:00
-- url     : https://prove2.me/submissions/06724b90-ad55-47b8-a87a-2e31945c45e9

import Definitions.hex_c8.hex_f4.Def_BrownOzawa_Quasicentral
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

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_pow_le_one {e : A} (he1 : ‖e‖ ≤ 1) (k : ℕ) : ‖e ^ k‖ ≤ 1 := by
  induction k with
  | zero =>
    rcases subsingleton_or_nontrivial A with h | h
    · simp [Subsingleton.elim (1 : A) 0]
    · simp
  | succ k ih =>
    rw [pow_succ']
    calc ‖e * e ^ k‖ ≤ ‖e‖ * ‖e ^ k‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1

/-! ### Commutators with functions of `e` -/

lemma norm_pow_commutator_le {e : A} (he1 : ‖e‖ ≤ 1) (x : A) (k : ℕ) :
    ‖e ^ k * x - x * e ^ k‖ ≤ k * ‖e * x - x * e‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : e ^ (k + 1) * x - x * e ^ (k + 1) =
        e * (e ^ k * x - x * e ^ k) + (e * x - x * e) * e ^ k := by
      rw [pow_succ']
      noncomm_ring
    rw [hid]
    calc ‖e * (e ^ k * x - x * e ^ k) + (e * x - x * e) * e ^ k‖
        ≤ ‖e‖ * ‖e ^ k * x - x * e ^ k‖ + ‖e * x - x * e‖ * ‖e ^ k‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (k * ‖e * x - x * e‖) + ‖e * x - x * e‖ * 1 := by
          gcongr
          exact norm_pow_le_one he1 k
      _ = (k + 1 : ℕ) * ‖e * x - x * e‖ := by push_cast; ring



lemma commConst_nonneg (p : ℝ[X]) : 0 ≤ commConst p :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma norm_aeval_commutator_le {e : A} (he1 : ‖e‖ ≤ 1) (x : A) (p : ℝ[X]) :
    ‖aeval e p * x - x * aeval e p‖ ≤ commConst p * ‖e * x - x * e‖ := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, commConst,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, mul_assoc]
  gcongr
  exact norm_pow_commutator_le he1 x k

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
theorem solution {x : A} {ι : Type*} {l : Filter ι} {e : ι → A}
    (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, ‖e i‖ ≤ 1)
    (hqc : Tendsto (fun i => e i * x - x * e i) l (𝓝 0)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun i => cfc g (e i) * x - x * cfc g (e i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * (‖x‖ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδpos
  set C := commConst p
  have hC := commConst_nonneg p
  have hev := (Metric.tendsto_nhds.mp hqc) (ε / (2 * (C + 1))) (by positivity)
  filter_upwards [hev] with i hi
  rw [dist_zero_right] at hi ⊢
  have hspec := spectrum_subset_Icc (he0 i) (he1 i)
  have hsa : IsSelfAdjoint (e i) := (he0 i).isSelfAdjoint
  set P := aeval (e i) p
  set D := cfc g (e i) - P
  have hD : ‖D‖ ≤ δ := by
    have hP : P = cfc (fun t => p.eval t) (e i) := (cfc_polynomial p (e i)).symm
    have hD' : D = cfc (fun t => g t - p.eval t) (e i) := by
      show cfc g (e i) - P = _
      rw [hP, cfc_sub g (fun t => p.eval t) (e i) (hg.mono hspec)
        p.continuous.continuousOn]
    rw [hD']
    refine norm_cfc_le hδpos.le fun t ht => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t (hspec ht)).le
  have hsplit : cfc g (e i) * x - x * cfc g (e i) = (D * x - x * D) + (P * x - x * P) := by
    simp only [D]
    noncomm_ring
  rw [hsplit]
  have h1 : ‖D * x - x * D‖ ≤ 2 * δ * ‖x‖ := by
    calc ‖D * x - x * D‖ ≤ ‖D‖ * ‖x‖ + ‖x‖ * ‖D‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ δ * ‖x‖ + ‖x‖ * δ := by gcongr
      _ = 2 * δ * ‖x‖ := by ring
  have h2 : ‖P * x - x * P‖ ≤ C * ‖e i * x - x * e i‖ := norm_aeval_commutator_le (he1 i) x p
  have h3 : 2 * δ * ‖x‖ < ε / 2 := by
    have : 2 * δ * ‖x‖ = ε / 2 * (‖x‖ / (‖x‖ + 1)) := by
      rw [hδ]; field_simp; ring
    rw [this]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have h4 : C * ‖e i * x - x * e i‖ ≤ ε / 2 := by
    calc C * ‖e i * x - x * e i‖ ≤ C * (ε / (2 * (C + 1))) := by gcongr
      _ = ε / 2 * (C / (C + 1)) := by field_simp
      _ ≤ ε / 2 * 1 := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
      _ = ε / 2 := mul_one _
  calc ‖(D * x - x * D) + (P * x - x * P)‖ ≤ ‖D * x - x * D‖ + ‖P * x - x * P‖ := norm_add_le _ _
    _ < ε := by linarith
