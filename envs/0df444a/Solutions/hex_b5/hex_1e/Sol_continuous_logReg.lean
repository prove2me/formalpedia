-- Prove2me | solution 1 for continuous_logReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:00.945375+00:00
-- url     : https://prove2.me/submissions/47de0659-2a0c-4ede-9d88-ab63d0c5dccf

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_45.hex_a9.Thm_hasFDerivAt_logReg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ε : ℝ} (hε : ε ≠ 0) : Continuous (logReg ε) :=
  continuous_iff_continuousAt.2 fun y => (hasFDerivAt_logReg hε y).continuousAt
