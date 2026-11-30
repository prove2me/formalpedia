-- Prove2me | solution 1 for continuous_dirDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:59.48759+00:00
-- url     : https://prove2.me/submissions/44001ffe-7837-4c99-96b2-1a89396eb5b4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (hh : ContDiff ℝ 1 h) (v : ℂ) : Continuous (dirDeriv h v) :=
  (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
