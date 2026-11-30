-- Prove2me | solution 1 for exp_two_pi_mul_I_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:50:30.986713+00:00
-- url     : https://prove2.me/submissions/2b4fe048-4e1f-497f-a7c2-df5a739e0d7a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution : cexp (((2 * π : ℝ) : ℂ) * I) = cexp (((0 : ℝ) : ℂ) * I) := by
  rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I]
  simp
