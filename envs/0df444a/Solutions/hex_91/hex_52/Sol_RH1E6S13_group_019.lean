-- Prove2me | solution 1 for RH1E6S13.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:40:59.375302+00:00
-- url     : https://prove2.me/submissions/0d75b7d6-70bb-4545-80d2-b13582baba31

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e0.hex_21.Thm_RH1E6S13_part_019_0
import Theorems.hex_fa.hex_22.Thm_RH1E6S13_part_019_1
import Theorems.hex_f6.hex_f3.Thm_RH1E6S13_part_019_2
import Theorems.hex_46.hex_b5.Thm_RH1E6S13_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_019 : RS5.BandZeros ((49831583141 : ℝ) / 65536) ((49867328335 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49831583141 : ℝ) / 65536) ((49867328335 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_019 <;> assumption
