-- Prove2me | solution 1 for RH1E6S07.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:01:10.199188+00:00
-- url     : https://prove2.me/submissions/f578da06-db3f-48f8-99b1-6ee75c0f8c45

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_14.hex_f8.Thm_RH1E6S07_part_062_0
import Theorems.hex_86.hex_dd.Thm_RH1E6S07_part_062_1
import Theorems.hex_4b.hex_90.Thm_RH1E6S07_part_062_2
import Theorems.hex_49.hex_f1.Thm_RH1E6S07_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_062 : RS5.BandZeros ((31803555967 : ℝ) / 65536) ((31840717879 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31803555967 : ℝ) / 65536) ((31840717879 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_062 <;> assumption
