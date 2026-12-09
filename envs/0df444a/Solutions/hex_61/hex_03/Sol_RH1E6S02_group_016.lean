-- Prove2me | solution 1 for RH1E6S02.group_016
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:51:11.125834+00:00
-- url     : https://prove2.me/submissions/4ebcd2f9-a98f-4d25-ad31-b4c11fe9b212

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a1.hex_7a.Thm_RH1E6S02_part_016_0
import Theorems.hex_d9.hex_c7.Thm_RH1E6S02_part_016_1
import Theorems.hex_d2.hex_8b.Thm_RH1E6S02_part_016_2
import Theorems.hex_fc.hex_1b.Thm_RH1E6S02_part_016_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_016 : RS5.BandZeros ((13751312169 : ℝ) / 65536) ((13791478915 : ℝ) / 65536) 1016 := by
  have g0 := part_016_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_016_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_016_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_016_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13751312169 : ℝ) / 65536) ((13791478915 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_016 <;> assumption
