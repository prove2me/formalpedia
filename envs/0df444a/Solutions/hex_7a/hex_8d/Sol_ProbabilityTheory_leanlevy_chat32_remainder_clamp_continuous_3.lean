-- Prove2me | solution 3 for ProbabilityTheory.leanlevy_chat32_remainder_clamp_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:16:32.184778+00:00
-- url     : https://prove2.me/submissions/6869374c-f880-4643-9bb6-bee6b1b08e40

import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Theorems.hex_46.hex_76.Thm_ProbabilityTheory_leanlevy_chat31_smallBall_remainder_continuous
import Theorems.hex_14.hex_1c.Thm_ProbabilityTheory_leanlevy_chat31_smallBall_remainder_norm_le_crude
open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal ENNReal ComplexOrder Real
theorem solution (r : ℝ) (ξ : ℝ) :
    Continuous (fun x : ℝ =>
      (fun y : ℝ => exp ((↑y : ℂ) * ↑ξ * I) - 1 - (↑y : ℂ) * ↑ξ * I + ((↑y : ℂ) * ↑ξ) ^ 2 / 2)
        (max (-r) (min x r))) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold max; try unfold min; first | fun_prop | continuity | measurability | simp_all | aesop)
