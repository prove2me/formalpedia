-- Prove2me | solution 1 for RH1E6S14.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:55:50.702074+00:00
-- url     : https://prove2.me/submissions/5d7b8752-75b4-47eb-9aa4-03ea3cc24dad

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_80.hex_dd.Thm_RH1E6S14_part_071_0
import Theorems.hex_a1.hex_dd.Thm_RH1E6S14_part_071_1
import Theorems.hex_25.hex_52.Thm_RH1E6S14_part_071_2
import Theorems.hex_e0.hex_ff.Thm_RH1E6S14_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_071 : RS5.BandZeros ((54950739105 : ℝ) / 65536) ((54986191353 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54950739105 : ℝ) / 65536) ((54986191353 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_071 <;> assumption
