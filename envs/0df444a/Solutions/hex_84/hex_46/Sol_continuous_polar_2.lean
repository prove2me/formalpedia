-- Prove2me | solution 2 for continuous_polar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:07.836295+00:00
-- url     : https://prove2.me/submissions/d4cd2ac5-c36b-4665-80ce-fae9581fb44c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
