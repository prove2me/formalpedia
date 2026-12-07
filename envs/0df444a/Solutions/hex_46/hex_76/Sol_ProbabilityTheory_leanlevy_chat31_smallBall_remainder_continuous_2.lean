-- Prove2me | solution 2 for ProbabilityTheory.leanlevy_chat31_smallBall_remainder_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:57:04.130481+00:00
-- url     : https://prove2.me/submissions/4d26a668-2107-463e-bd97-1eb73fa4360f

import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal ENNReal ComplexOrder Real
theorem solution (ξ : ℝ) :
    Continuous (fun x : ℝ =>
      exp ((↑x : ℂ) * ↑ξ * I) - 1 - (↑x : ℂ) * ↑ξ * I
        + ((↑x : ℂ) * ↑ξ) ^ 2 / 2) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
