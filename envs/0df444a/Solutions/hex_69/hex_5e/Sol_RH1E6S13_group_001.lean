-- Prove2me | solution 1 for RH1E6S13.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T18:03:04.271353+00:00
-- url     : https://prove2.me/submissions/d5dcf0db-0031-42f5-944c-71783b103f2e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d4.hex_6b.Thm_RH1E6S13_part_001_0
import Theorems.hex_77.hex_85.Thm_RH1E6S13_part_001_1
import Theorems.hex_06.hex_51.Thm_RH1E6S13_part_001_2
import Theorems.hex_d5.hex_39.Thm_RH1E6S13_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_001 : RS5.BandZeros ((49187793070 : ℝ) / 65536) ((49223586811 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49187793070 : ℝ) / 65536) ((49223586811 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_001 <;> assumption
