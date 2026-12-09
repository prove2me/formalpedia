-- Prove2me | solution 1 for RH1E6S10.group_078
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:41:11.72583+00:00
-- url     : https://prove2.me/submissions/3c712b22-e503-47e3-8ef6-bdcfcd2c64ca

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_82.hex_1d.Thm_RH1E6S10_part_078_0
import Theorems.hex_d5.hex_af.Thm_RH1E6S10_part_078_1
import Theorems.hex_c2.hex_71.Thm_RH1E6S10_part_078_2
import Theorems.hex_62.hex_91.Thm_RH1E6S10_part_078_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_078 : RS5.BandZeros ((42158719688 : ℝ) / 65536) ((42194973803 : ℝ) / 65536) 1016 := by
  have g0 := part_078_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_078_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_078_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_078_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42158719688 : ℝ) / 65536) ((42194973803 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_078 <;> assumption
