-- Prove2me | solution 1 for exists_radius_fderiv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:34.456912+00:00
-- url     : https://prove2.me/submissions/59e725fe-ae2d-4539-9863-d5d85ddb94ba

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {h : ℂ → ℝ} (hc : HasCompactSupport h) (w : ℂ) :
    ∃ R > 0, ∀ y : ℂ, R < ‖y‖ → fderiv ℝ h (w - y) = 0 ∧ h (w - y) = 0 := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨‖w‖ + |R₀| + 1, by positivity, fun y hy => ?_⟩
  have hnot : w - y ∉ tsupport h := by
    intro hm
    have := mem_closedBall_zero_iff.1 (hR₀ hm)
    have h2 : ‖y‖ ≤ ‖w‖ + ‖w - y‖ := by
      calc ‖y‖ = ‖w - (w - y)‖ := by simp
        _ ≤ ‖w‖ + ‖w - y‖ := norm_sub_le _ _
    linarith [le_abs_self R₀]
  exact ⟨image_eq_zero_of_notMem_tsupport (fun hm => hnot (tsupport_fderiv_subset ℝ hm)),
    image_eq_zero_of_notMem_tsupport hnot⟩
