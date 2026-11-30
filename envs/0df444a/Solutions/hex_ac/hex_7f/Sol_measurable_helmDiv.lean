-- Prove2me | solution 1 for measurable_helmDiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:30.733301+00:00
-- url     : https://prove2.me/submissions/4e2801ef-28ee-41a4-96f1-108543c51d21

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} {F : ℂ → ℂ} (hF : Continuous F) :
    Measurable (helmDiv k F) := by
  unfold helmDiv helmSymb
  fun_prop
