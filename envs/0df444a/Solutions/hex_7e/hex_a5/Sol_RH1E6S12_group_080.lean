-- Prove2me | solution 1 for RH1E6S12.group_080
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:24:45.731802+00:00
-- url     : https://prove2.me/submissions/52ee3795-239b-44d5-87fc-134691c2905c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_16.hex_22.Thm_RH1E6S12_part_080_0
import Theorems.hex_bb.hex_0b.Thm_RH1E6S12_part_080_1
import Theorems.hex_f7.hex_7b.Thm_RH1E6S12_part_080_2
import Theorems.hex_b8.hex_88.Thm_RH1E6S12_part_080_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_080 : RS5.BandZeros ((48747703864 : ℝ) / 65536) ((48783516527 : ℝ) / 65536) 1016 := by
  have g0 := part_080_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_080_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_080_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_080_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48747703864 : ℝ) / 65536) ((48783516527 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_080 <;> assumption
