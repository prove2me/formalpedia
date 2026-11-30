-- Prove2me | solution 1 for holA_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:34:22.563431+00:00
-- url     : https://prove2.me/submissions/18b60f76-fb57-4f89-b72f-2325333638ef

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_d9.hex_6b.Thm_inner_holA_self
public import Theorems.hex_91.hex_b4.Thm_jac_nonneg


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : (holA G k r).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h : ⟪holA G k r x, x⟫_ℂ =
      ((∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ‖holW G k r θ x 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_holA_self k hG hr, Complex.conj_ofReal]
  rw [h, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨rfl, intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_⟩
  exact mul_nonneg (jac_nonneg hr.1 θ) (by positivity)
