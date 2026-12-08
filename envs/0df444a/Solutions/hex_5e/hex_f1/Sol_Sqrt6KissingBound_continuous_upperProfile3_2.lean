-- Prove2me | solution 2 for Sqrt6KissingBound.continuous_upperProfile3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:08.536374+00:00
-- url     : https://prove2.me/submissions/efb12d04-6da4-4f41-9dc0-8655e7ff249f

import Definitions.hex_fd.hex_2f.Def_Sqrt6KissingBound_CenteredBody
import Definitions.hex_35.hex_b7.Def_Sqrt6KissingBound_BallVolumes
import Definitions.hex_a1.hex_3d.Def_Sqrt6KissingBound_DimensionThree
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory intervalIntegral
open scoped Interval Real
theorem solution : Continuous upperProfile3 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold upperProfile3; first | fun_prop | continuity | measurability | simp_all | aesop)
