-- Prove2me | solution 1 for RH1E6S03.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T05:58:21.140675+00:00
-- url     : https://prove2.me/submissions/65d53282-9b0d-4cfc-9577-657d30e9b01b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_37.hex_fc.Thm_RH1E6S03_part_015_0
import Theorems.hex_e3.hex_85.Thm_RH1E6S03_part_015_1
import Theorems.hex_a0.hex_18.Thm_RH1E6S03_part_015_2
import Theorems.hex_0f.hex_85.Thm_RH1E6S03_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_015 : RS5.BandZeros ((16975506154 : ℝ) / 65536) ((17014870536 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((16975506154 : ℝ) / 65536) ((17014870536 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_015 <;> assumption
