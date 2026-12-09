-- Prove2me | solution 1 for RH1E6S15.group_066
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:09:35.376263+00:00
-- url     : https://prove2.me/submissions/44633daa-8234-4fd8-a881-5d3a9a657889

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_33.hex_7d.Thm_RH1E6S15_part_066_0
import Theorems.hex_ba.hex_51.Thm_RH1E6S15_part_066_1
import Theorems.hex_89.hex_f7.Thm_RH1E6S15_part_066_2
import Theorems.hex_da.hex_58.Thm_RH1E6S15_part_066_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_066 : RS5.BandZeros ((58038500967 : ℝ) / 65536) ((58073779961 : ℝ) / 65536) 1016 := by
  have g0 := part_066_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_066_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_066_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_066_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58038500967 : ℝ) / 65536) ((58073779961 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_066 <;> assumption
