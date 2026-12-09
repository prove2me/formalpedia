-- Prove2me | solution 1 for RH1E6S13.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:49:34.192802+00:00
-- url     : https://prove2.me/submissions/53ccf6d5-2ebd-498b-b2eb-9756d8905a97

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a0.hex_ae.Thm_RH1E6S13_part_023_0
import Theorems.hex_44.hex_cd.Thm_RH1E6S13_part_023_1
import Theorems.hex_e0.hex_b8.Thm_RH1E6S13_part_023_2
import Theorems.hex_6b.hex_18.Thm_RH1E6S13_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_023 : RS5.BandZeros ((49974541996 : ℝ) / 65536) ((50010296033 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49974541996 : ℝ) / 65536) ((50010296033 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_023 <;> assumption
