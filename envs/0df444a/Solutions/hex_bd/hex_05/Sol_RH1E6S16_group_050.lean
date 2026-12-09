-- Prove2me | solution 1 for RH1E6S16.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:13:42.634701+00:00
-- url     : https://prove2.me/submissions/0c5a9df0-d368-41fc-906c-6c242a337978

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bb.hex_79.Thm_RH1E6S16_part_050_0
import Theorems.hex_0b.hex_fb.Thm_RH1E6S16_part_050_1
import Theorems.hex_b7.hex_d4.Thm_RH1E6S16_part_050_2
import Theorems.hex_c8.hex_54.Thm_RH1E6S16_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_050 : RS5.BandZeros ((60742138517 : ℝ) / 65536) ((60777297769 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60742138517 : ℝ) / 65536) ((60777297769 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_050 <;> assumption
