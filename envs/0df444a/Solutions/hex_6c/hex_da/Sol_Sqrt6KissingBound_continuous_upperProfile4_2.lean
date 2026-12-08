-- Prove2me | solution 2 for Sqrt6KissingBound.continuous_upperProfile4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.127496+00:00
-- url     : https://prove2.me/submissions/809f7f2e-dea0-4d9e-b8fa-137940218071

import Definitions.hex_fd.hex_2f.Def_Sqrt6KissingBound_CenteredBody
import Definitions.hex_35.hex_b7.Def_Sqrt6KissingBound_BallVolumes
import Definitions.hex_47.hex_48.Def_Sqrt6KissingBound_DimensionFour
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory intervalIntegral
open scoped Interval Real
set_option maxHeartbeats 800000
theorem solution : Continuous upperProfile4 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold upperProfile4; first | fun_prop | continuity | measurability | simp_all | aesop)
