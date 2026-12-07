-- Prove2me | solution 2 for Sqrt6KissingBound.upperProfile3_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:15.420011+00:00
-- url     : https://prove2.me/submissions/cd2771b5-0358-4ed3-b632-aa16df26522c

import Definitions.hex_fd.hex_2f.Def_Sqrt6KissingBound_CenteredBody
import Definitions.hex_35.hex_b7.Def_Sqrt6KissingBound_BallVolumes
import Definitions.hex_a1.hex_3d.Def_Sqrt6KissingBound_DimensionThree
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory intervalIntegral
open scoped Interval Real
theorem solution (t : ℝ) : 0 ≤ upperProfile3 t := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
