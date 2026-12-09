-- Prove2me | solution 1 for RH1E6S12.group_040
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:32:59.171187+00:00
-- url     : https://prove2.me/submissions/9ac13721-efa1-4f8d-a093-5a63399f9630

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_88.hex_16.Thm_RH1E6S12_part_040_0
import Theorems.hex_48.hex_d4.Thm_RH1E6S12_part_040_1
import Theorems.hex_30.hex_a4.Thm_RH1E6S12_part_040_2
import Theorems.hex_93.hex_37.Thm_RH1E6S12_part_040_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_040 : RS5.BandZeros ((47313330070 : ℝ) / 65536) ((47349220917 : ℝ) / 65536) 1016 := by
  have g0 := part_040_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_040_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_040_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_040_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47313330070 : ℝ) / 65536) ((47349220917 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_040 <;> assumption
