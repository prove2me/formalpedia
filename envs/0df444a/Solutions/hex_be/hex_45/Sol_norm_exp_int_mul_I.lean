-- Prove2me | solution 1 for norm_exp_int_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:58.160045+00:00
-- url     : https://prove2.me/submissions/2cdfe40a-2767-4b9e-b98a-98085e0b9c1f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (m : ℤ) (θ : ℝ) : ‖cexp (m * θ * I)‖ = 1 := by
  rw [show (m : ℂ) * θ * I = ((m * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
