-- Prove2me | solution 1 for RH1E6S13.group_011
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:39:17.130863+00:00
-- url     : https://prove2.me/submissions/482c0562-130f-442e-84f7-a8e992fd7713

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7d.hex_72.Thm_RH1E6S13_part_011_0
import Theorems.hex_1b.hex_d7.Thm_RH1E6S13_part_011_1
import Theorems.hex_5a.hex_7c.Thm_RH1E6S13_part_011_2
import Theorems.hex_dd.hex_42.Thm_RH1E6S13_part_011_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_011 : RS5.BandZeros ((49545533749 : ℝ) / 65536) ((49581305326 : ℝ) / 65536) 1016 := by
  have g0 := part_011_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_011_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_011_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_011_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49545533749 : ℝ) / 65536) ((49581305326 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_011 <;> assumption
