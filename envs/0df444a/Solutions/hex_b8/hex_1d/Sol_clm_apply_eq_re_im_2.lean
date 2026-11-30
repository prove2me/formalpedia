-- Prove2me | solution 2 for clm_apply_eq_re_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:06:12.921388+00:00
-- url     : https://prove2.me/submissions/ad18296b-0b67-4b3e-9140-a81bd00d3f7e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution (T : ℂ →L[ℝ] ℝ) (v : ℂ) : T v = v.re * T 1 + v.im * T Complex.I := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
