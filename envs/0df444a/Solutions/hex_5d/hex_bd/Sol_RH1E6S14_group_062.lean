-- Prove2me | solution 1 for RH1E6S14.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:13:56.285634+00:00
-- url     : https://prove2.me/submissions/718c7715-45b6-4155-a727-4d20662ffc94

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2b.hex_5e.Thm_RH1E6S14_part_062_0
import Theorems.hex_1b.hex_48.Thm_RH1E6S14_part_062_1
import Theorems.hex_a2.hex_8a.Thm_RH1E6S14_part_062_2
import Theorems.hex_42.hex_cd.Thm_RH1E6S14_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_062 : RS5.BandZeros ((54631605379 : ℝ) / 65536) ((54667072240 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54631605379 : ℝ) / 65536) ((54667072240 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_062 <;> assumption
