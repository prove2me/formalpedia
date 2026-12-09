-- Prove2me | solution 1 for RH1E6S04.group_083
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:10:37.914636+00:00
-- url     : https://prove2.me/submissions/dac12292-b5db-4386-8ea8-00a40352a58f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e7.hex_84.Thm_RH1E6S04_part_083_0
import Theorems.hex_67.hex_ea.Thm_RH1E6S04_part_083_1
import Theorems.hex_84.hex_2a.Thm_RH1E6S04_part_083_2
import Theorems.hex_80.hex_f2.Thm_RH1E6S04_part_083_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_083 : RS5.BandZeros ((22860908051 : ℝ) / 65536) ((22899191697 : ℝ) / 65536) 1016 := by
  have g0 := part_083_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_083_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_083_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_083_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22860908051 : ℝ) / 65536) ((22899191697 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_083 <;> assumption
