-- Prove2me | solution 1 for RH1E6S10.group_085
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:58:06.118874+00:00
-- url     : https://prove2.me/submissions/3e1ce514-56f4-4ebc-8e41-150067617153

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a9.hex_af.Thm_RH1E6S10_part_085_0
import Theorems.hex_ac.hex_78.Thm_RH1E6S10_part_085_1
import Theorems.hex_f1.hex_10.Thm_RH1E6S10_part_085_2
import Theorems.hex_9d.hex_95.Thm_RH1E6S10_part_085_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_085 : RS5.BandZeros ((42412495411 : ℝ) / 65536) ((42448739603 : ℝ) / 65536) 1016 := by
  have g0 := part_085_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_085_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_085_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_085_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42412495411 : ℝ) / 65536) ((42448739603 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_085 <;> assumption
