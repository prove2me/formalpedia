-- Prove2me | solution 1 for RH1E6S08.group_088
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:19:36.357184+00:00
-- url     : https://prove2.me/submissions/06701152-aafc-4cb5-9a2b-d39b9ff494e8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cf.hex_91.Thm_RH1E6S08_part_088_0
import Theorems.hex_b8.hex_39.Thm_RH1E6S08_part_088_1
import Theorems.hex_1b.hex_c5.Thm_RH1E6S08_part_088_2
import Theorems.hex_69.hex_14.Thm_RH1E6S08_part_088_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_088 : RS5.BandZeros ((36016728578 : ℝ) / 65536) ((36044800000 : ℝ) / 65536) 775 := by
  have g0 := part_088_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_088_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_088_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_088_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((36016728578 : ℝ) / 65536) ((36044800000 : ℝ) / 65536) 775 := by
  apply RH1E6S08.group_088 <;> assumption
