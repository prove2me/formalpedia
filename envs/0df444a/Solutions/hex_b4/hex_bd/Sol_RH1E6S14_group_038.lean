-- Prove2me | solution 1 for RH1E6S14.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:56:04.89236+00:00
-- url     : https://prove2.me/submissions/a0985a4f-83ed-43c5-b734-bc0fa58b8dd2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_83.hex_2d.Thm_RH1E6S14_part_038_0
import Theorems.hex_c6.hex_80.Thm_RH1E6S14_part_038_1
import Theorems.hex_c7.hex_9a.Thm_RH1E6S14_part_038_2
import Theorems.hex_b8.hex_33.Thm_RH1E6S14_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_038 : RS5.BandZeros ((53779825043 : ℝ) / 65536) ((53815344153 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53779825043 : ℝ) / 65536) ((53815344153 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_038 <;> assumption
