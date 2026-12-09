-- Prove2me | solution 1 for RH1E6S14.group_089
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:46:18.341692+00:00
-- url     : https://prove2.me/submissions/f96692fe-8aa7-438e-8f0b-75df0bc7ccc8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_af.hex_da.Thm_RH1E6S14_part_089_0
import Theorems.hex_0a.hex_ad.Thm_RH1E6S14_part_089_1
import Theorems.hex_d1.hex_6d.Thm_RH1E6S14_part_089_2
import Theorems.hex_a0.hex_4b.Thm_RH1E6S14_part_089_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_089 : RS5.BandZeros ((55588518710 : ℝ) / 65536) ((55623940592 : ℝ) / 65536) 1016 := by
  have g0 := part_089_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_089_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_089_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_089_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55588518710 : ℝ) / 65536) ((55623940592 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_089 <;> assumption
