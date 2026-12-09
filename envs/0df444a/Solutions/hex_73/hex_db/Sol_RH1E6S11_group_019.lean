-- Prove2me | solution 1 for RH1E6S11.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:08:17.938494+00:00
-- url     : https://prove2.me/submissions/1a8383d2-57be-497f-a713-814f8cfa525e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_19.hex_b4.Thm_RH1E6S11_part_019_0
import Theorems.hex_c3.hex_b6.Thm_RH1E6S11_part_019_1
import Theorems.hex_b7.hex_af.Thm_RH1E6S11_part_019_2
import Theorems.hex_79.hex_dc.Thm_RH1E6S11_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_019 : RS5.BandZeros ((43286322693 : ℝ) / 65536) ((43322502992 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43286322693 : ℝ) / 65536) ((43322502992 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_019 <;> assumption
