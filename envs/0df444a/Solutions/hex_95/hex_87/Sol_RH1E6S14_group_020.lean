-- Prove2me | solution 1 for RH1E6S14.group_020
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:52:39.456796+00:00
-- url     : https://prove2.me/submissions/be3ca112-76da-4787-b5e4-64290d5bd48c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5b.hex_a7.Thm_RH1E6S14_part_020_0
import Theorems.hex_80.hex_f9.Thm_RH1E6S14_part_020_1
import Theorems.hex_8d.hex_bc.Thm_RH1E6S14_part_020_2
import Theorems.hex_28.hex_00.Thm_RH1E6S14_part_020_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_020 : RS5.BandZeros ((53140201014 : ℝ) / 65536) ((53175770433 : ℝ) / 65536) 1016 := by
  have g0 := part_020_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_020_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_020_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_020_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53140201014 : ℝ) / 65536) ((53175770433 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_020 <;> assumption
