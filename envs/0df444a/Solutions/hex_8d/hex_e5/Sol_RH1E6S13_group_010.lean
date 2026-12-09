-- Prove2me | solution 1 for RH1E6S13.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:33:29.430315+00:00
-- url     : https://prove2.me/submissions/63841049-7f21-4598-bc2b-0255b2daa665

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_75.hex_22.Thm_RH1E6S13_part_010_0
import Theorems.hex_c7.hex_62.Thm_RH1E6S13_part_010_1
import Theorems.hex_2d.hex_30.Thm_RH1E6S13_part_010_2
import Theorems.hex_3e.hex_89.Thm_RH1E6S13_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_010 : RS5.BandZeros ((49509759964 : ℝ) / 65536) ((49545533749 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49509759964 : ℝ) / 65536) ((49545533749 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_010 <;> assumption
