-- Prove2me | solution 1 for hasFDerivAt_holo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:31.792136+00:00
-- url     : https://prove2.me/submissions/f3dced67-20b2-4ef6-894f-7ab7b2ca8b84

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {G : ℂ → ℂ} {c y : ℂ} (h : HasDerivAt G c y) :
    HasFDerivAt G ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) y :=
  h.hasFDerivAt.restrictScalars ℝ
