-- Prove2me | solution 1 for memLp_truncDisk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:50:20.391749+00:00
-- url     : https://prove2.me/submissions/6eed51fa-e0aa-47d1-ac78-95ef325dafcf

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
    MemLp (truncDisk u x r) 2 := by
  unfold truncDisk
  rw [memLp_indicator_iff_restrict measurableSet_closedBall]
  rw [memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_closedBall)]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall x r) ((hu.norm).pow 2)
