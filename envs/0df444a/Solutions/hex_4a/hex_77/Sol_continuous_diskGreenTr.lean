-- Prove2me | solution 1 for continuous_diskGreenTr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:10.093334+00:00
-- url     : https://prove2.me/submissions/d97cbf7b-80a8-49bf-a0e5-3698716fb211

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b1.hex_b2.Thm_continuous_logTr

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {t : ℝ} (ht : 0 < t) :
    Continuous (Function.uncurry (diskGreenTr t)) := by
  unfold diskGreenTr Function.uncurry
  have h := continuous_logTr ht
  fun_prop
