-- Prove2me | solution 2 for norm_coefAng_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:53.657559+00:00
-- url     : https://prove2.me/submissions/f9aa789a-8263-46f0-9dcb-195b82026b94

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_4a.hex_f2.Thm_norm_opX_le
public import Theorems.hex_e0.hex_f9.Thm_norm_opY_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (F : ℂ → ℂ) (k r θ : ℝ) :
    ‖coefAng F k r θ‖ ≤ 2 * |k| * ‖dAng F r θ‖ := by
  unfold coefAng
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := Complex.abs_re_le_norm (dAng F r θ)
  have h2 := Complex.abs_im_le_norm (dAng F r θ)
  have h3 := norm_opX_le k
  have h4 := norm_opY_le k
  calc |(dAng F r θ).re| * ‖opX k‖ + |(dAng F r θ).im| * ‖opY k‖
      ≤ ‖dAng F r θ‖ * |k| + ‖dAng F r θ‖ * |k| := by gcongr
    _ = 2 * |k| * ‖dAng F r θ‖ := by ring
