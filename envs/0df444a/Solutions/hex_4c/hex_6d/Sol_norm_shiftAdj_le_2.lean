-- Prove2me | solution 2 for norm_shiftAdj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:47.468384+00:00
-- url     : https://prove2.me/submissions/0c508e2d-6929-4b9b-b45e-0ad18a8c233e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution : ‖shiftAdj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
