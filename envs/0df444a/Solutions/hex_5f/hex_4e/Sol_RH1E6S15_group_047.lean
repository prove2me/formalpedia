-- Prove2me | solution 1 for RH1E6S15.group_047
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T10:55:57.568888+00:00
-- url     : https://prove2.me/submissions/c4d86ef5-1aab-4b36-890a-aa816d30d5d1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_46.hex_4f.Thm_RH1E6S15_part_047_0
import Theorems.hex_23.hex_45.Thm_RH1E6S15_part_047_1
import Theorems.hex_35.hex_d7.Thm_RH1E6S15_part_047_2
import Theorems.hex_e9.hex_dc.Thm_RH1E6S15_part_047_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_047 : RS5.BandZeros ((57367709973 : ℝ) / 65536) ((57403038467 : ℝ) / 65536) 1016 := by
  have g0 := part_047_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_047_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_047_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_047_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57367709973 : ℝ) / 65536) ((57403038467 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_047 <;> assumption
