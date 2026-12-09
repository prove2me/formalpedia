-- Prove2me | solution 1 for RH1E6S06.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:29:04.066269+00:00
-- url     : https://prove2.me/submissions/65d0eee1-470e-4970-b2f5-3f13440a6297

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_80.hex_5f.Thm_RH1E6S06_part_048_0
import Theorems.hex_56.hex_cb.Thm_RH1E6S06_part_048_1
import Theorems.hex_b3.hex_ea.Thm_RH1E6S06_part_048_2
import Theorems.hex_10.hex_4c.Thm_RH1E6S06_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_048 : RS5.BandZeros ((28024327552 : ℝ) / 65536) ((28061954869 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28024327552 : ℝ) / 65536) ((28061954869 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_048 <;> assumption
