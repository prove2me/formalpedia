-- Prove2me | solution 1 for RH1E6S15.group_005
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:19:10.056037+00:00
-- url     : https://prove2.me/submissions/490354b4-70e6-4603-b8f8-8561b9a3bc43

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ba.hex_a5.Thm_RH1E6S15_part_005_0
import Theorems.hex_24.hex_82.Thm_RH1E6S15_part_005_1
import Theorems.hex_92.hex_9a.Thm_RH1E6S15_part_005_2
import Theorems.hex_a3.hex_17.Thm_RH1E6S15_part_005_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_005 : RS5.BandZeros ((55882604632 : ℝ) / 65536) ((55917982604 : ℝ) / 65536) 1016 := by
  have g0 := part_005_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_005_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_005_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_005_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((55882604632 : ℝ) / 65536) ((55917982604 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_005 <;> assumption
