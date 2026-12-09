-- Prove2me | solution 1 for RH1E6S04.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:30:14.508731+00:00
-- url     : https://prove2.me/submissions/21a41f56-18f1-4ce6-ae53-3c356a607b58

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c2.hex_0b.Thm_RH1E6S04_part_052_0
import Theorems.hex_ea.hex_6e.Thm_RH1E6S04_part_052_1
import Theorems.hex_cc.hex_f4.Thm_RH1E6S04_part_052_2
import Theorems.hex_bf.hex_04.Thm_RH1E6S04_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_052 : RS5.BandZeros ((21670836586 : ℝ) / 65536) ((21709327245 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21670836586 : ℝ) / 65536) ((21709327245 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_052 <;> assumption
