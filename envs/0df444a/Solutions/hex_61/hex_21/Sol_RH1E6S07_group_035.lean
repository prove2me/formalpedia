-- Prove2me | solution 1 for RH1E6S07.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:47:04.441292+00:00
-- url     : https://prove2.me/submissions/76de0063-30cc-47f7-b7e5-dc4a7b491f10

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7f.hex_42.Thm_RH1E6S07_part_035_0
import Theorems.hex_ea.hex_14.Thm_RH1E6S07_part_035_1
import Theorems.hex_46.hex_a3.Thm_RH1E6S07_part_035_2
import Theorems.hex_92.hex_35.Thm_RH1E6S07_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_035 : RS5.BandZeros ((30798475608 : ℝ) / 65536) ((30835754965 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30798475608 : ℝ) / 65536) ((30835754965 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_035 <;> assumption
