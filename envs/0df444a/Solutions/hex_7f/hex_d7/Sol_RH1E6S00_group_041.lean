-- Prove2me | solution 1 for RH1E6S00.group_041
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:17:18.744172+00:00
-- url     : https://prove2.me/submissions/096b2910-eed9-4382-b2c8-63b495b38e3b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b3.hex_09.Thm_RH1E6S00_part_041_0
import Theorems.hex_21.hex_6e.Thm_RH1E6S00_part_041_1
import Theorems.hex_a4.hex_b3.Thm_RH1E6S00_part_041_2
import Theorems.hex_09.hex_3a.Thm_RH1E6S00_part_041_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_041 : RS5.BandZeros ((8304254578 : ℝ) / 65536) ((8346452374 : ℝ) / 65536) 1016 := by
  have g0 := part_041_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_041_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_041_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_041_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8304254578 : ℝ) / 65536) ((8346452374 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_041 <;> assumption
