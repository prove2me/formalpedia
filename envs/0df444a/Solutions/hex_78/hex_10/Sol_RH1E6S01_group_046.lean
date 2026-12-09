-- Prove2me | solution 1 for RH1E6S01.group_046
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:04:35.693661+00:00
-- url     : https://prove2.me/submissions/16f8b37e-b033-4c61-b49d-b09343f7dd25

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_96.hex_c5.Thm_RH1E6S01_part_046_0
import Theorems.hex_60.hex_1c.Thm_RH1E6S01_part_046_1
import Theorems.hex_a6.hex_7e.Thm_RH1E6S01_part_046_2
import Theorems.hex_c3.hex_3c.Thm_RH1E6S01_part_046_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_046 : RS5.BandZeros ((11722478600 : ℝ) / 65536) ((11763291682 : ℝ) / 65536) 1016 := by
  have g0 := part_046_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_046_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_046_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_046_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11722478600 : ℝ) / 65536) ((11763291682 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_046 <;> assumption
