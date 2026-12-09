-- Prove2me | solution 1 for RH1E6S10.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:28:11.709333+00:00
-- url     : https://prove2.me/submissions/9eb9f2f6-89a7-42a5-8aef-e696798f6532

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0c.hex_ec.Thm_RH1E6S10_part_052_0
import Theorems.hex_da.hex_04.Thm_RH1E6S10_part_052_1
import Theorems.hex_79.hex_5f.Thm_RH1E6S10_part_052_2
import Theorems.hex_a4.hex_e4.Thm_RH1E6S10_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_052 : RS5.BandZeros ((41214914000 : ℝ) / 65536) ((41251239370 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41214914000 : ℝ) / 65536) ((41251239370 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_052 <;> assumption
