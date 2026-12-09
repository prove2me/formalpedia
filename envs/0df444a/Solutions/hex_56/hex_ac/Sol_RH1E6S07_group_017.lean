-- Prove2me | solution 1 for RH1E6S07.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:51:33.3674+00:00
-- url     : https://prove2.me/submissions/17beb3ba-87a1-4286-854d-2bebccc2fab4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b1.hex_97.Thm_RH1E6S07_part_017_0
import Theorems.hex_9c.hex_c2.Thm_RH1E6S07_part_017_1
import Theorems.hex_9b.hex_bb.Thm_RH1E6S07_part_017_2
import Theorems.hex_f2.hex_3e.Thm_RH1E6S07_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_017 : RS5.BandZeros ((30126781671 : ℝ) / 65536) ((30164122779 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30126781671 : ℝ) / 65536) ((30164122779 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_017 <;> assumption
