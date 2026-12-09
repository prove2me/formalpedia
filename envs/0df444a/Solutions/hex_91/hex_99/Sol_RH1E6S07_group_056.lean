-- Prove2me | solution 1 for RH1E6S07.group_056
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:45:55.900428+00:00
-- url     : https://prove2.me/submissions/61edc4a7-3eb0-464d-91e2-68d9ae9b5087

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_39.hex_ab.Thm_RH1E6S07_part_056_0
import Theorems.hex_ba.hex_71.Thm_RH1E6S07_part_056_1
import Theorems.hex_d5.hex_94.Thm_RH1E6S07_part_056_2
import Theorems.hex_3f.hex_6b.Thm_RH1E6S07_part_056_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_056 : RS5.BandZeros ((31580441882 : ℝ) / 65536) ((31617639447 : ℝ) / 65536) 1016 := by
  have g0 := part_056_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_056_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_056_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_056_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31580441882 : ℝ) / 65536) ((31617639447 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_056 <;> assumption
