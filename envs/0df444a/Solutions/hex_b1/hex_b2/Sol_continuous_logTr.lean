-- Prove2me | solution 1 for continuous_logTr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:10.647939+00:00
-- url     : https://prove2.me/submissions/0f1f9e20-bebb-4470-a630-ac81501e00e3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {t : ℝ} (ht : 0 < t) : Continuous (logTr t) := by
  unfold logTr
  exact (continuous_id.max continuous_const).log fun x => (ht.trans_le (le_max_right x t)).ne'
