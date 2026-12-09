-- Prove2me | solution 1 for RH1E6S15.group_065
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:06:51.639596+00:00
-- url     : https://prove2.me/submissions/93faf405-e23a-4969-998b-ae188fb10465

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b0.hex_87.Thm_RH1E6S15_part_065_0
import Theorems.hex_3b.hex_36.Thm_RH1E6S15_part_065_1
import Theorems.hex_e9.hex_2c.Thm_RH1E6S15_part_065_2
import Theorems.hex_8c.hex_7a.Thm_RH1E6S15_part_065_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_065 : RS5.BandZeros ((58003204750 : ℝ) / 65536) ((58038500967 : ℝ) / 65536) 1016 := by
  have g0 := part_065_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_065_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_065_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_065_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58003204750 : ℝ) / 65536) ((58038500967 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_065 <;> assumption
