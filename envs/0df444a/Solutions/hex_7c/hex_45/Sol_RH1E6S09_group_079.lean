-- Prove2me | solution 1 for RH1E6S09.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T15:55:03.067485+00:00
-- url     : https://prove2.me/submissions/255eeb71-e7a2-4f7d-89e9-bb9a442eb97a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6c.hex_aa.Thm_RH1E6S09_part_079_0
import Theorems.hex_23.hex_37.Thm_RH1E6S09_part_079_1
import Theorems.hex_b2.hex_4a.Thm_RH1E6S09_part_079_2
import Theorems.hex_d2.hex_50.Thm_RH1E6S09_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_079 : RS5.BandZeros ((38939163237 : ℝ) / 65536) ((38975661541 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38939163237 : ℝ) / 65536) ((38975661541 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_079 <;> assumption
