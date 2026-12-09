-- Prove2me | solution 1 for RH1E6S15.group_025
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:44:48.203828+00:00
-- url     : https://prove2.me/submissions/485a5e2d-d2d8-4acd-ba19-2d21eec61903

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_43.hex_51.Thm_RH1E6S15_part_025_0
import Theorems.hex_52.hex_32.Thm_RH1E6S15_part_025_1
import Theorems.hex_b0.hex_c8.Thm_RH1E6S15_part_025_2
import Theorems.hex_c1.hex_0d.Thm_RH1E6S15_part_025_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_025 : RS5.BandZeros ((56590216246 : ℝ) / 65536) ((56625563803 : ℝ) / 65536) 1016 := by
  have g0 := part_025_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_025_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_025_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_025_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56590216246 : ℝ) / 65536) ((56625563803 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_025 <;> assumption
