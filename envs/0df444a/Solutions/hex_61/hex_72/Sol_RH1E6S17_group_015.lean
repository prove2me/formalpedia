-- Prove2me | solution 1 for RH1E6S17.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T20:33:47.73695+00:00
-- url     : https://prove2.me/submissions/bf547fbf-80c8-46c8-a93d-82896d9ef7dd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_59.hex_58.Thm_RH1E6S17_part_015_0
import Theorems.hex_90.hex_84.Thm_RH1E6S17_part_015_1
import Theorems.hex_69.hex_3d.Thm_RH1E6S17_part_015_2
import Theorems.hex_d6.hex_5e.Thm_RH1E6S17_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_015 : RS5.BandZeros ((62785211087 : ℝ) / 65536) ((62820264466 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62785211087 : ℝ) / 65536) ((62820264466 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_015 <;> assumption
