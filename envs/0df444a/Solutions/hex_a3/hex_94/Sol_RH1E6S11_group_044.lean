-- Prove2me | solution 1 for RH1E6S11.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:19:06.566253+00:00
-- url     : https://prove2.me/submissions/eb3cd858-381b-4899-9c08-b57b91f1ddb9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_57.hex_4b.Thm_RH1E6S11_part_044_0
import Theorems.hex_f2.hex_15.Thm_RH1E6S11_part_044_1
import Theorems.hex_f4.hex_fc.Thm_RH1E6S11_part_044_2
import Theorems.hex_98.hex_37.Thm_RH1E6S11_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_044 : RS5.BandZeros ((44190043690 : ℝ) / 65536) ((44226168368 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44190043690 : ℝ) / 65536) ((44226168368 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_044 <;> assumption
