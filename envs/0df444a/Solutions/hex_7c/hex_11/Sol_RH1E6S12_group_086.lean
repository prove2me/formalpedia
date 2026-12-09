-- Prove2me | solution 1 for RH1E6S12.group_086
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:39:12.769875+00:00
-- url     : https://prove2.me/submissions/8e139fd7-cd35-46ae-b9bb-c6c24828f96f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_43.hex_ea.Thm_RH1E6S12_part_086_0
import Theorems.hex_4b.hex_ea.Thm_RH1E6S12_part_086_1
import Theorems.hex_11.hex_b0.Thm_RH1E6S12_part_086_2
import Theorems.hex_ca.hex_5a.Thm_RH1E6S12_part_086_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_086 : RS5.BandZeros ((48962532956 : ℝ) / 65536) ((48998326462 : ℝ) / 65536) 1016 := by
  have g0 := part_086_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_086_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_086_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_086_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48962532956 : ℝ) / 65536) ((48998326462 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_086 <;> assumption
