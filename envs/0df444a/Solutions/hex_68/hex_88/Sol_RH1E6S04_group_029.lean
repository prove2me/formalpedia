-- Prove2me | solution 1 for RH1E6S04.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:35:26.621482+00:00
-- url     : https://prove2.me/submissions/b6c3dff0-3183-47e3-a793-fef127a8d43a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e9.hex_37.Thm_RH1E6S04_part_029_0
import Theorems.hex_1d.hex_73.Thm_RH1E6S04_part_029_1
import Theorems.hex_09.hex_12.Thm_RH1E6S04_part_029_2
import Theorems.hex_b5.hex_a6.Thm_RH1E6S04_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_029 : RS5.BandZeros ((20784023505 : ℝ) / 65536) ((20822643505 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20784023505 : ℝ) / 65536) ((20822643505 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_029 <;> assumption
