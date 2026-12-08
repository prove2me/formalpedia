-- Prove2me | solution 3 for ProbabilityTheory.leanlevy_chat31_smallBall_remainder_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:52:33.74197+00:00
-- url     : https://prove2.me/submissions/ce939ecf-c530-4a37-adf8-9424e66ddd08

import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal ENNReal ComplexOrder Real
theorem solution (ξ : ℝ) :
    Continuous (fun x : ℝ =>
      exp ((↑x : ℂ) * ↑ξ * I) - 1 - (↑x : ℂ) * ↑ξ * I
        + ((↑x : ℂ) * ↑ξ) ^ 2 / 2) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
