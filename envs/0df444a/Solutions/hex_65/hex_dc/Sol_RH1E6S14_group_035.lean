-- Prove2me | solution 1 for RH1E6S14.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:46:50.403203+00:00
-- url     : https://prove2.me/submissions/621664f7-3297-428a-b1f9-9ffc2c0fa541

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ea.hex_81.Thm_RH1E6S14_part_035_0
import Theorems.hex_6c.hex_17.Thm_RH1E6S14_part_035_1
import Theorems.hex_c2.hex_cd.Thm_RH1E6S14_part_035_2
import Theorems.hex_fa.hex_e4.Thm_RH1E6S14_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_035 : RS5.BandZeros ((53673263469 : ℝ) / 65536) ((53708768347 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53673263469 : ℝ) / 65536) ((53708768347 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_035 <;> assumption
