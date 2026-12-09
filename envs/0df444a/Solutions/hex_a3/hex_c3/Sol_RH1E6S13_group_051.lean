-- Prove2me | solution 1 for RH1E6S13.group_051
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:51:58.39154+00:00
-- url     : https://prove2.me/submissions/8e41466f-efd7-4ed5-93eb-3d7c28649fcd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0e.hex_22.Thm_RH1E6S13_part_051_0
import Theorems.hex_59.hex_4d.Thm_RH1E6S13_part_051_1
import Theorems.hex_c4.hex_9d.Thm_RH1E6S13_part_051_2
import Theorems.hex_7d.hex_d2.Thm_RH1E6S13_part_051_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_051 : RS5.BandZeros ((50974344477 : ℝ) / 65536) ((51010029362 : ℝ) / 65536) 1016 := by
  have g0 := part_051_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_051_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_051_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_051_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50974344477 : ℝ) / 65536) ((51010029362 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_051 <;> assumption
