-- Prove2me | solution 1 for RH1E6S14.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:19:59.86789+00:00
-- url     : https://prove2.me/submissions/0087eac7-3b48-41da-baa7-56190c268342

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0d.hex_1c.Thm_RH1E6S14_part_027_0
import Theorems.hex_34.hex_f7.Thm_RH1E6S14_part_027_1
import Theorems.hex_07.hex_a3.Thm_RH1E6S14_part_027_2
import Theorems.hex_7e.hex_a1.Thm_RH1E6S14_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_027 : RS5.BandZeros ((53389023591 : ℝ) / 65536) ((53424576598 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53389023591 : ℝ) / 65536) ((53424576598 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_027 <;> assumption
