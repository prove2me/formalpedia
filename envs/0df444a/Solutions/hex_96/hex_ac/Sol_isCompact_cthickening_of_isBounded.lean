-- Prove2me | solution 1 for isCompact_cthickening_of_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:37.490243+00:00
-- url     : https://prove2.me/submissions/ff736236-91a1-43de-b35d-849971586bf3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {B : Set ℂ} (hBb : Bornology.IsBounded B) (δ : ℝ) :
    IsCompact (cthickening δ B) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hBb.cthickening
