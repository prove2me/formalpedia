-- Prove2me | solution 1 for RH1E6S14.group_040
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:23:07.934025+00:00
-- url     : https://prove2.me/submissions/1adf55f3-d1b4-4ec1-8072-622f948cbaa4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b6.hex_82.Thm_RH1E6S14_part_040_0
import Theorems.hex_84.hex_be.Thm_RH1E6S14_part_040_1
import Theorems.hex_d9.hex_d0.Thm_RH1E6S14_part_040_2
import Theorems.hex_c5.hex_80.Thm_RH1E6S14_part_040_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_040 : RS5.BandZeros ((53850843006 : ℝ) / 65536) ((53886344718 : ℝ) / 65536) 1016 := by
  have g0 := part_040_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_040_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_040_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_040_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53850843006 : ℝ) / 65536) ((53886344718 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_040 <;> assumption
