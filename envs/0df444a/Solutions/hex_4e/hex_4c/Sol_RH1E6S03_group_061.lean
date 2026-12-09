-- Prove2me | solution 1 for RH1E6S03.group_061
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:39:00.958842+00:00
-- url     : https://prove2.me/submissions/71307fb8-1ff4-4594-a79d-a1ee4333d155

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0f.hex_61.Thm_RH1E6S03_part_061_0
import Theorems.hex_c0.hex_07.Thm_RH1E6S03_part_061_1
import Theorems.hex_70.hex_55.Thm_RH1E6S03_part_061_2
import Theorems.hex_c8.hex_26.Thm_RH1E6S03_part_061_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_061 : RS5.BandZeros ((18777755405 : ℝ) / 65536) ((18816750017 : ℝ) / 65536) 1016 := by
  have g0 := part_061_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_061_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_061_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_061_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18777755405 : ℝ) / 65536) ((18816750017 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_061 <;> assumption
