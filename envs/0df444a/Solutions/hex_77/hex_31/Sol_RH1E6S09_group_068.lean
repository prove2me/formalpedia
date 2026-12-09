-- Prove2me | solution 1 for RH1E6S09.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T14:21:01.913296+00:00
-- url     : https://prove2.me/submissions/03c197a0-6a8a-4ac7-aeea-c06049697012

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c3.hex_82.Thm_RH1E6S09_part_068_0
import Theorems.hex_71.hex_31.Thm_RH1E6S09_part_068_1
import Theorems.hex_14.hex_b1.Thm_RH1E6S09_part_068_2
import Theorems.hex_2e.hex_da.Thm_RH1E6S09_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_068 : RS5.BandZeros ((38537306515 : ℝ) / 65536) ((38573844151 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38537306515 : ℝ) / 65536) ((38573844151 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_068 <;> assumption
