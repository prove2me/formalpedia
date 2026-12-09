-- Prove2me | solution 1 for RH1E6S16.group_085
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:15:33.547845+00:00
-- url     : https://prove2.me/submissions/9ecaedf4-be16-444b-b8b5-1ac58e43370f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_91.hex_47.Thm_RH1E6S16_part_085_0
import Theorems.hex_60.hex_42.Thm_RH1E6S16_part_085_1
import Theorems.hex_0f.hex_eb.Thm_RH1E6S16_part_085_2
import Theorems.hex_d3.hex_aa.Thm_RH1E6S16_part_085_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_085 : RS5.BandZeros ((61971413219 : ℝ) / 65536) ((62006481313 : ℝ) / 65536) 1016 := by
  have g0 := part_085_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_085_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_085_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_085_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61971413219 : ℝ) / 65536) ((62006481313 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_085 <;> assumption
