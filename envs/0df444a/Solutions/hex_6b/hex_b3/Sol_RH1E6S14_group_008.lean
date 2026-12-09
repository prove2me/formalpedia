-- Prove2me | solution 1 for RH1E6S14.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:12:06.258656+00:00
-- url     : https://prove2.me/submissions/0707fe90-e2d6-4616-8f7b-457b5f7fe13c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_77.hex_9f.Thm_RH1E6S14_part_008_0
import Theorems.hex_f4.hex_af.Thm_RH1E6S14_part_008_1
import Theorems.hex_10.hex_8e.Thm_RH1E6S14_part_008_2
import Theorems.hex_e8.hex_b3.Thm_RH1E6S14_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_008 : RS5.BandZeros ((52713475182 : ℝ) / 65536) ((52749055718 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52713475182 : ℝ) / 65536) ((52749055718 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_008 <;> assumption
