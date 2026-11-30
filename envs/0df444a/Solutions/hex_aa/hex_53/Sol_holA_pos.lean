-- Prove2me | solution 1 for holA_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:01.403674+00:00
-- url     : https://prove2.me/submissions/9ac1febe-10e4-43a9-a14b-ae2290f7411e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac
public import Theorems.hex_91.hex_b4.Thm_jac_nonneg
public import Theorems.hex_8c.hex_ce.Thm_jac_pos
public import Theorems.hex_fd.hex_74.Thm_re_inner_holA
public import Theorems.hex_c1.hex_9f.Thm_eq_zero_of_holW_apply_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : L2N} (hz : z ≠ 0) :
    0 < RCLike.re ⟪z, holA G k r z⟫_ℂ := by
  have hr' := Ioo_subset_Ico_self hr
  rw [re_inner_holA k hG hr' z]
  refine intervalIntegral.integral_pos (by positivity) ?_ ?_ ?_
  · refine (continuous_jac hG hr').continuousOn.mul ?_
    have h1 : ContinuousOn (fun θ => holW G k r θ z 0) (Icc 0 (2 * π)) := by
      have h0 : ContinuousOn (fun θ => holW G k r θ z) (Icc 0 (2 * π)) :=
        (continuousOn_holW k hG hr').clm_apply continuousOn_const
      have := (coordCLM 0).continuous.comp_continuousOn h0
      simpa [Function.comp_def] using this
    exact (h1.norm).pow 2
  · intro θ _
    exact mul_nonneg (jac_nonneg hr.1.le θ) (by positivity)
  · by_contra hcon
    push_neg at hcon
    apply hz
    refine eq_zero_of_holW_apply_zero k hG hinj hk hr z fun θ hθ => ?_
    have h1 := hcon θ hθ
    have h2 := jac_pos hG hinj hr θ
    have h3 : ‖holW G k r θ z 0‖ ^ 2 ≤ 0 := by
      by_contra h; push_neg at h; linarith [mul_pos h2 h]
    have : ‖holW G k r θ z 0‖ = 0 := by nlinarith [norm_nonneg (holW G k r θ z 0)]
    exact norm_eq_zero.1 this
