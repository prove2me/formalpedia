-- Prove2me | solution 1 for RH1E6S16.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:47:54.080012+00:00
-- url     : https://prove2.me/submissions/6e1e60ca-47c9-4ccb-8d81-f14571ae3835

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_85.hex_20.Thm_RH1E6S16_part_027_0
import Theorems.hex_27.hex_08.Thm_RH1E6S16_part_027_1
import Theorems.hex_71.hex_04.Thm_RH1E6S16_part_027_2
import Theorems.hex_94.hex_18.Thm_RH1E6S16_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_027 : RS5.BandZeros ((59933199346 : ℝ) / 65536) ((59968378265 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59933199346 : ℝ) / 65536) ((59968378265 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_027 <;> assumption
