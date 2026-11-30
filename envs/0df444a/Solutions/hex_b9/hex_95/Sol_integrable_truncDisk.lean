-- Prove2me | solution 1 for integrable_truncDisk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:50:28.085348+00:00
-- url     : https://prove2.me/submissions/c766c753-dd8d-4e71-894d-8ae677952f1a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {u : ℂ → ℂ} {x : ℂ} {r : ℝ} (hu : ContinuousOn u (closedBall x r)) :
    Integrable (truncDisk u x r) := by
  unfold truncDisk
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall x r) hu
