-- Prove2me | solution 1 for clm_eq_re_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:14.090191+00:00
-- url     : https://prove2.me/submissions/f96d2d3e-d142-4f0b-b38c-e457b130c79a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b8.hex_1d.Thm_clm_apply_eq_re_im

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution (T : ℂ →L[ℝ] ℝ) : T = T 1 • Complex.reCLM + T Complex.I • Complex.imCLM := by
  ext v
  simp [clm_apply_eq_re_im T v, mul_comm]
