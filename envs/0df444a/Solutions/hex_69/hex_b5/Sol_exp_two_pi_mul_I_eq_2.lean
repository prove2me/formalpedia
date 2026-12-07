-- Prove2me | solution 2 for exp_two_pi_mul_I_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:03.127577+00:00
-- url     : https://prove2.me/submissions/1b36a250-10b9-4073-8b21-7fd706fbb958

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution : cexp (((2 * π : ℝ) : ℂ) * I) = cexp (((0 : ℝ) : ℂ) * I) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
