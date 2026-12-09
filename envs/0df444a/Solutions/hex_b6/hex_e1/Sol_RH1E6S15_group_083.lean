-- Prove2me | solution 1 for RH1E6S15.group_083
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:24:00.850467+00:00
-- url     : https://prove2.me/submissions/9c391cd5-de94-4c16-844c-2bc50ad4c549

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_66.Thm_RH1E6S15_part_083_0
import Theorems.hex_46.hex_e1.Thm_RH1E6S15_part_083_1
import Theorems.hex_44.hex_6b.Thm_RH1E6S15_part_083_2
import Theorems.hex_2c.hex_41.Thm_RH1E6S15_part_083_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_083 : RS5.BandZeros ((58638113307 : ℝ) / 65536) ((58673356989 : ℝ) / 65536) 1016 := by
  have g0 := part_083_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_083_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_083_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_083_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58638113307 : ℝ) / 65536) ((58673356989 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_083 <;> assumption
