-- Prove2me | solution 1 for cutB_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:57.190359+00:00
-- url     : https://prove2.me/submissions/4deae0f9-0757-4378-9e6e-1af0eba2cdb4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (t : ℝ) (z : ℂ) : 0 ≤ cutB t z := Real.smoothTransition.nonneg _
