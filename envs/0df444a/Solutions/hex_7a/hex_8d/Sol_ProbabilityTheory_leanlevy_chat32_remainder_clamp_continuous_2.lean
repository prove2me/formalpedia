-- Prove2me | solution 2 for ProbabilityTheory.leanlevy_chat32_remainder_clamp_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:59:38.741186+00:00
-- url     : https://prove2.me/submissions/16b9d1cb-6204-47cb-978d-a5d0d9a72aab

import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Theorems.hex_46.hex_76.Thm_ProbabilityTheory_leanlevy_chat31_smallBall_remainder_continuous
import Theorems.hex_14.hex_1c.Thm_ProbabilityTheory_leanlevy_chat31_smallBall_remainder_norm_le_crude
open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal ENNReal ComplexOrder Real
theorem solution (r : ℝ) (ξ : ℝ) :
    Continuous (fun x : ℝ =>
      (fun y : ℝ => exp ((↑y : ℂ) * ↑ξ * I) - 1 - (↑y : ℂ) * ↑ξ * I + ((↑y : ℂ) * ↑ξ) ^ 2 / 2)
        (max (-r) (min x r))) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
