-- Prove2me | solution 2 for Sqrt6KissingBound.lower_profile_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:49.123631+00:00
-- url     : https://prove2.me/submissions/e88e8ca5-009d-44a8-a561-b78224c2b32e

import Definitions.hex_bd.hex_cc.Def_Sqrt6KissingBound_StandardGeometry
import Definitions.hex_89.hex_fc.Def_Sqrt6KissingBound_ProfileVolume
import Definitions.hex_ed.hex_72.Def_Sqrt6KissingBound_BiconeGeometry
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory
theorem solution {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t / s3_bg := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
