-- Prove2me | solution 1 for RH1E6S07.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:41:22.850818+00:00
-- url     : https://prove2.me/submissions/603c5d67-5462-4eb3-8f53-f7025c8aca54

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_35.hex_82.Thm_RH1E6S07_part_033_0
import Theorems.hex_66.hex_c9.Thm_RH1E6S07_part_033_1
import Theorems.hex_59.hex_5b.Thm_RH1E6S07_part_033_2
import Theorems.hex_4b.hex_a1.Thm_RH1E6S07_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_033 : RS5.BandZeros ((30723910944 : ℝ) / 65536) ((30761187120 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30723910944 : ℝ) / 65536) ((30761187120 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_033 <;> assumption
