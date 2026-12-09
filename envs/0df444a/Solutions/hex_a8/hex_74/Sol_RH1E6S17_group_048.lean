-- Prove2me | solution 1 for RH1E6S17.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:38:38.01345+00:00
-- url     : https://prove2.me/submissions/ccabf4f6-b0cb-419b-baa8-b87f7d7b0403

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f0.hex_e3.Thm_RH1E6S17_part_048_0
import Theorems.hex_02.hex_a5.Thm_RH1E6S17_part_048_1
import Theorems.hex_61.hex_f3.Thm_RH1E6S17_part_048_2
import Theorems.hex_82.hex_b7.Thm_RH1E6S17_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_048 : RS5.BandZeros ((63941113555 : ℝ) / 65536) ((63976096228 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63941113555 : ℝ) / 65536) ((63976096228 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_048 <;> assumption
