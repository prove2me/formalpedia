-- Prove2me | solution 1 for RH1E6S14.group_034
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:46:48.290117+00:00
-- url     : https://prove2.me/submissions/49ef1165-5b58-47f2-8c4d-69c04fa62108

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ac.hex_fa.Thm_RH1E6S14_part_034_0
import Theorems.hex_ee.hex_17.Thm_RH1E6S14_part_034_1
import Theorems.hex_23.hex_29.Thm_RH1E6S14_part_034_2
import Theorems.hex_8a.hex_ec.Thm_RH1E6S14_part_034_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_034 : RS5.BandZeros ((53637759062 : ℝ) / 65536) ((53673263469 : ℝ) / 65536) 1016 := by
  have g0 := part_034_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_034_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_034_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_034_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53637759062 : ℝ) / 65536) ((53673263469 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_034 <;> assumption
