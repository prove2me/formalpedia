-- Prove2me | solution 2 for continuous_polytopeDirectionalValue_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:24.050872+00:00
-- url     : https://prove2.me/submissions/9653adca-9e4e-49c2-b7ea-0637f4dc9539

import Definitions.hex_75.hex_0d.Def_Operator_Crouzeix_PolytopeSoftSupportCurvature
import Definitions.hex_a7.hex_21.Def_Operator_Crouzeix_SmoothSupportEnvelope
set_option autoImplicit false
open Complex Metric Set
open scoped ComplexConjugate
theorem solution (theta : ℝ) :
    Continuous (fun z : ℂ => polytopeDirectionalValue z theta) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
