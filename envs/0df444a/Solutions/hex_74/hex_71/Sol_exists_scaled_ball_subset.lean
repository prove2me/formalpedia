-- Prove2me | solution 1 for exists_scaled_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:43.972019+00:00
-- url     : https://prove2.me/submissions/0f4b1af2-5f72-47e4-a15b-455b75027b4f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hDU : closedBall (0 : ℂ) r ⊆ U) : ∃ R0 > 1, ball (0 : ℂ) (r * R0) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hU hDU
  refine ⟨(r + δ) / r, by rw [gt_iff_lt, one_lt_div hr]; linarith, ?_⟩
  rw [mul_div_cancel₀ _ hr.ne', add_comm, ← thickening_closedBall hδ hr.le]
  exact hsub
