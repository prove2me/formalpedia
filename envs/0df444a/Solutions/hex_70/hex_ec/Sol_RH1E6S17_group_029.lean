-- Prove2me | solution 1 for RH1E6S17.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:35:38.727823+00:00
-- url     : https://prove2.me/submissions/3fa1fc9f-e6e5-4ce3-aff2-013759de3722

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e8.hex_6c.Thm_RH1E6S17_part_029_0
import Theorems.hex_29.hex_a1.Thm_RH1E6S17_part_029_1
import Theorems.hex_3e.hex_11.Thm_RH1E6S17_part_029_2
import Theorems.hex_55.hex_30.Thm_RH1E6S17_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_029 : RS5.BandZeros ((63275809696 : ℝ) / 65536) ((63310822998 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63275809696 : ℝ) / 65536) ((63310822998 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_029 <;> assumption
