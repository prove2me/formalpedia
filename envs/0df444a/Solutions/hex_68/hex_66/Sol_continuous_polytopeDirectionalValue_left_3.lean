-- Prove2me | solution 3 for continuous_polytopeDirectionalValue_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.610582+00:00
-- url     : https://prove2.me/submissions/f57aad4f-fb11-49cd-8a2a-47881ac805de

import Definitions.hex_75.hex_0d.Def_Operator_Crouzeix_PolytopeSoftSupportCurvature
import Definitions.hex_a7.hex_21.Def_Operator_Crouzeix_SmoothSupportEnvelope
set_option autoImplicit false
open Complex Metric Set
open scoped ComplexConjugate
theorem solution (theta : ℝ) :
    Continuous (fun z : ℂ => polytopeDirectionalValue z theta) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold polytopeDirectionalValue; try unfold theta; first | fun_prop | continuity | measurability | simp_all | aesop)
