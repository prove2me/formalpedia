-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ChA.gs_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:52:08.746905+00:00
-- url     : https://prove2.me/submissions/b0c036b8-e503-4037-bc4f-d67c421f774e

import Definitions.hex_9a.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsShortRealSpan
import Definitions.hex_fe.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemSpanC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA
namespace ReciprocityTheory.ChartRestriction.G.I2.ChA
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ} (v : Fin k → V)
    (hv : Orthonormal ℂ v) (p pt : V) (hpt : ∀ i, inner ℂ (v i) pt = 0) (δ : ℝ)
    (he : ‖p - pt‖ ≤ δ) :
    (∀ j, inner ℂ (v j) (p - ∑ i, inner ℂ (v i) p • v i) = 0) ∧
      ‖pt‖ - δ ≤ ‖p - ∑ i, inner ℂ (v i) p • v i‖ ∧ ∑ i, ‖inner ℂ (v i) p‖ ^ 2 ≤ δ ^ 2 := by
  have hq : ∀ x : V, ∀ j, inner ℂ (v j) (x - ∑ i, inner ℂ (v i) x • v i) = 0 := by
    intro x j
    rw [inner_sub_right, hv.inner_right_fintype, sub_self]
  have hpr : ∀ i, inner ℂ (v i) p = inner ℂ (v i) (p - pt) := by
    intro i
    rw [inner_sub_right, hpt i, sub_zero]
  refine ⟨hq p, ?_, ?_⟩
  · set r := p - pt with hr
    have hqeq : (∑ i, inner ℂ (v i) p • v i) = ∑ i, inner ℂ (v i) r • v i := by
      simp_rw [hpr]
    have hres : ‖r - ∑ i, inner ℂ (v i) r • v i‖ ≤ ‖r‖ := by
      have horth : inner ℂ (∑ i, inner ℂ (v i) r • v i) (r - ∑ i, inner ℂ (v i) r • v i) = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [inner_smul_left, hq r i, mul_zero]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [add_sub_cancel] at hpy
      nlinarith [norm_nonneg (r - ∑ i, inner ℂ (v i) r • v i), norm_nonneg r,
        sq_nonneg ‖∑ i, inner ℂ (v i) r • v i‖]
    have hdecomp : p - ∑ i, inner ℂ (v i) p • v i = pt + (r - ∑ i, inner ℂ (v i) r • v i) := by
      rw [hqeq, hr]
      abel
    rw [hdecomp]
    have h1 := norm_sub_norm_le pt (-(r - ∑ i, inner ℂ (v i) r • v i))
    rw [norm_neg, sub_neg_eq_add] at h1
    linarith
  · calc ∑ i, ‖inner ℂ (v i) p‖ ^ 2 = ∑ i, ‖inner ℂ (v i) (p - pt)‖ ^ 2 := by simp_rw [hpr]
      _ ≤ ‖p - pt‖ ^ 2 := hv.sum_inner_products_le (p - pt)
      _ ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
end ReciprocityTheory.ChartRestriction.G.I2.ChA
