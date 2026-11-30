-- Prove2me | solution 1 for integral_norm_truncDisk_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:50:34.620249+00:00
-- url     : https://prove2.me/submissions/02175e31-c866-4a6d-80f6-dcc089bdce1f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (u : ℂ → ℂ) (x : ℂ) (r : ℝ) :
    ∫ t, ‖truncDisk u x r t‖ ^ 2 = ∫ t in closedBall x r, ‖u t‖ ^ 2 := by
  rw [← integral_indicator measurableSet_closedBall]
  congr 1; funext t
  by_cases ht : t ∈ closedBall x r <;> simp [truncDisk, ht]
