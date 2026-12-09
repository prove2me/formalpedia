-- Prove2me | solution 1 for RH1E6S15.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T10:55:59.612831+00:00
-- url     : https://prove2.me/submissions/6d2851fb-f34e-4e3a-ba33-67e00ac7eda8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c8.hex_2e.Thm_RH1E6S15_part_048_0
import Theorems.hex_be.hex_b3.Thm_RH1E6S15_part_048_1
import Theorems.hex_cb.hex_14.Thm_RH1E6S15_part_048_2
import Theorems.hex_a4.hex_6b.Thm_RH1E6S15_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_048 : RS5.BandZeros ((57403038467 : ℝ) / 65536) ((57438356976 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57403038467 : ℝ) / 65536) ((57438356976 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_048 <;> assumption
