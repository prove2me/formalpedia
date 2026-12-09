-- Prove2me | solution 1 for RH1E6S09.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:20:40.729612+00:00
-- url     : https://prove2.me/submissions/c7360b01-d56b-44de-bfb4-614001053f82

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_82.hex_47.Thm_RH1E6S09_part_022_0
import Theorems.hex_88.hex_47.Thm_RH1E6S09_part_022_1
import Theorems.hex_a2.hex_3a.Thm_RH1E6S09_part_022_2
import Theorems.hex_e1.hex_b4.Thm_RH1E6S09_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_022 : RS5.BandZeros ((36852779249 : ℝ) / 65536) ((36889469852 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36852779249 : ℝ) / 65536) ((36889469852 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_022 <;> assumption
