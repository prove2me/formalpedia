-- Prove2me | solution 1 for RH1E6S10.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:59:01.856114+00:00
-- url     : https://prove2.me/submissions/1f47b9e2-6178-4c9e-9024-b99fe4569f1f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_45.hex_69.Thm_RH1E6S10_part_063_0
import Theorems.hex_3d.hex_ad.Thm_RH1E6S10_part_063_1
import Theorems.hex_e4.hex_5b.Thm_RH1E6S10_part_063_2
import Theorems.hex_98.hex_c7.Thm_RH1E6S10_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_063 : RS5.BandZeros ((41614439066 : ℝ) / 65536) ((41650734042 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41614439066 : ℝ) / 65536) ((41650734042 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_063 <;> assumption
