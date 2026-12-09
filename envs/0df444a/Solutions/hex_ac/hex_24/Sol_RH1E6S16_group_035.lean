-- Prove2me | solution 1 for RH1E6S16.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:21:33.19368+00:00
-- url     : https://prove2.me/submissions/8fe7c035-330e-4507-8054-d371a25223a6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d0.hex_46.Thm_RH1E6S16_part_035_0
import Theorems.hex_16.hex_45.Thm_RH1E6S16_part_035_1
import Theorems.hex_94.hex_da.Thm_RH1E6S16_part_035_2
import Theorems.hex_cb.hex_c6.Thm_RH1E6S16_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_035 : RS5.BandZeros ((60214678735 : ℝ) / 65536) ((60249840473 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60214678735 : ℝ) / 65536) ((60249840473 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_035 <;> assumption
