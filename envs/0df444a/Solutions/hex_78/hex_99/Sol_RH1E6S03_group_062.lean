-- Prove2me | solution 1 for RH1E6S03.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:41:32.411926+00:00
-- url     : https://prove2.me/submissions/1e9c31a0-4985-4e44-a287-ec5e11b7c9aa

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c9.hex_b8.Thm_RH1E6S03_part_062_0
import Theorems.hex_1a.hex_13.Thm_RH1E6S03_part_062_1
import Theorems.hex_1d.hex_c0.Thm_RH1E6S03_part_062_2
import Theorems.hex_b9.hex_38.Thm_RH1E6S03_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_062 : RS5.BandZeros ((18816750017 : ℝ) / 65536) ((18855756284 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18816750017 : ℝ) / 65536) ((18855756284 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_062 <;> assumption
