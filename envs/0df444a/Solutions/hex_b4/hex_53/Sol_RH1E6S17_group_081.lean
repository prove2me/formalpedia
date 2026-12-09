-- Prove2me | solution 1 for RH1E6S17.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:18:12.650577+00:00
-- url     : https://prove2.me/submissions/e4fd04da-1f37-4f91-a723-eddb1c3584c0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_58.hex_8a.Thm_RH1E6S17_part_081_0
import Theorems.hex_00.hex_26.Thm_RH1E6S17_part_081_1
import Theorems.hex_07.hex_51.Thm_RH1E6S17_part_081_2
import Theorems.hex_ee.hex_c0.Thm_RH1E6S17_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_081 : RS5.BandZeros ((65095261766 : ℝ) / 65536) ((65130192178 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65095261766 : ℝ) / 65536) ((65130192178 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_081 <;> assumption
