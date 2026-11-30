-- Prove2me | solution 1 for norm_fderiv_cutB_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:41.145257+00:00
-- url     : https://prove2.me/submissions/fc4f0480-ff25-4ec7-933f-07d7799f1140

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (z : ℂ) :
    ‖fderiv ℝ (cutB t) z‖ ≤ C * (2 * ‖z‖ / t) := by
  set q : ℂ → ℝ := fun y => (1 - ‖id y‖ ^ 2) * (1 / t) - 1
  have hq : HasFDerivAt q _ z :=
    ((((hasFDerivAt_id z).norm_sq).const_sub 1).mul_const (1 / t)).sub_const 1
  have hθ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q z)) (q z) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) |>.differentiableAt
      |>.hasDerivAt
  have h := hθ.comp_hasFDerivAt z hq
  have e : cutB t = Real.smoothTransition ∘ q := by
    funext y; simp only [cutB, q, id, Function.comp_apply]; rw [← div_eq_mul_one_div]
  rw [e, h.fderiv, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
  rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖((innerSL ℝ) (id z)).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤ ‖z‖ := by
    refine ((innerSL ℝ (id z)).opNorm_comp_le _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 : ‖(2 : ℕ) • ((innerSL ℝ) (id z)).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤ 2 * ‖z‖ := by
    rw [two_nsmul]
    refine (norm_add_le _ _).trans ?_
    linarith
  calc 1 / t * ‖(2 : ℕ) • ((innerSL ℝ) (id z)).comp (ContinuousLinearMap.id ℝ ℂ)‖
      ≤ 1 / t * (2 * ‖z‖) := by gcongr
    _ = 2 * ‖z‖ / t := by ring
