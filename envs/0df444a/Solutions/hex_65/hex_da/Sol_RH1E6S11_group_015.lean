-- Prove2me | solution 1 for RH1E6S11.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:57:02.420458+00:00
-- url     : https://prove2.me/submissions/cfe14c44-48e7-466c-95a7-6f8ba4571fb6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_03.hex_4c.Thm_RH1E6S11_part_015_0
import Theorems.hex_b5.hex_7d.Thm_RH1E6S11_part_015_1
import Theorems.hex_10.hex_6d.Thm_RH1E6S11_part_015_2
import Theorems.hex_b9.hex_01.Thm_RH1E6S11_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_015 : RS5.BandZeros ((43141575315 : ℝ) / 65536) ((43177748282 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43141575315 : ℝ) / 65536) ((43177748282 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_015 <;> assumption
