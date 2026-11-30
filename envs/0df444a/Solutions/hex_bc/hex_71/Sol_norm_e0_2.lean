-- Prove2me | solution 2 for norm_e0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:27:20.310642+00:00
-- url     : https://prove2.me/submissions/9a6ce360-6d20-4fc3-a3fd-88ad1f346c8d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
