-- Prove2me | solution 1 for RH1E6S04.group_030
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:40:24.461782+00:00
-- url     : https://prove2.me/submissions/7478212c-0004-4751-a0db-431d01717ef8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ab.hex_b9.Thm_RH1E6S04_part_030_0
import Theorems.hex_da.hex_04.Thm_RH1E6S04_part_030_1
import Theorems.hex_60.hex_f6.Thm_RH1E6S04_part_030_2
import Theorems.hex_05.hex_57.Thm_RH1E6S04_part_030_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_030 : RS5.BandZeros ((20822643505 : ℝ) / 65536) ((20861275900 : ℝ) / 65536) 1016 := by
  have g0 := part_030_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_030_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_030_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_030_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20822643505 : ℝ) / 65536) ((20861275900 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_030 <;> assumption
