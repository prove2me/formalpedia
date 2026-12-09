-- Prove2me | solution 1 for RH1E6S17.group_016
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T20:40:04.961084+00:00
-- url     : https://prove2.me/submissions/2a70869f-c8d9-45fe-8a3e-96924f65fd0e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e5.hex_d5.Thm_RH1E6S17_part_016_0
import Theorems.hex_80.hex_cc.Thm_RH1E6S17_part_016_1
import Theorems.hex_22.hex_b6.Thm_RH1E6S17_part_016_2
import Theorems.hex_8a.hex_e3.Thm_RH1E6S17_part_016_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_016 : RS5.BandZeros ((62820264466 : ℝ) / 65536) ((62855316208 : ℝ) / 65536) 1016 := by
  have g0 := part_016_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_016_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_016_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_016_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62820264466 : ℝ) / 65536) ((62855316208 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_016 <;> assumption
