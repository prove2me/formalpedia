-- Prove2me | solution 1 for RH1E6S11.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:19:08.518155+00:00
-- url     : https://prove2.me/submissions/c2274f20-55b6-4428-b4f4-0d9bf3f0a6ce

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f0.hex_a8.Thm_RH1E6S11_part_045_0
import Theorems.hex_07.hex_70.Thm_RH1E6S11_part_045_1
import Theorems.hex_9b.hex_47.Thm_RH1E6S11_part_045_2
import Theorems.hex_24.hex_f1.Thm_RH1E6S11_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_045 : RS5.BandZeros ((44226168368 : ℝ) / 65536) ((44262281613 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44226168368 : ℝ) / 65536) ((44262281613 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_045 <;> assumption
