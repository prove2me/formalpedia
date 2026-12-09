-- Prove2me | solution 1 for RH1E6S07.group_032
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:37:53.534642+00:00
-- url     : https://prove2.me/submissions/31410d36-d5b8-401a-9ff8-69933c0d2c3f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b2.hex_d0.Thm_RH1E6S07_part_032_0
import Theorems.hex_70.hex_5e.Thm_RH1E6S07_part_032_1
import Theorems.hex_bb.hex_22.Thm_RH1E6S07_part_032_2
import Theorems.hex_24.hex_72.Thm_RH1E6S07_part_032_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_032 : RS5.BandZeros ((30686608612 : ℝ) / 65536) ((30723910944 : ℝ) / 65536) 1016 := by
  have g0 := part_032_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_032_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_032_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_032_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30686608612 : ℝ) / 65536) ((30723910944 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_032 <;> assumption
