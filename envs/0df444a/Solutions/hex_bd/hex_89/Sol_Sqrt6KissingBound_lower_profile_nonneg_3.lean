-- Prove2me | solution 3 for Sqrt6KissingBound.lower_profile_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:44:51.844429+00:00
-- url     : https://prove2.me/submissions/97d4e58a-bde9-44ed-8372-e9e271b4861c

import Definitions.hex_bd.hex_cc.Def_Sqrt6KissingBound_StandardGeometry
import Definitions.hex_89.hex_fc.Def_Sqrt6KissingBound_ProfileVolume
import Definitions.hex_ed.hex_72.Def_Sqrt6KissingBound_BiconeGeometry
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory
theorem solution {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t / s3_bg := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold s3_bg; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
