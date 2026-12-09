-- Prove2me | solution 1 for RH1E6S01.group_056
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:25:07.176018+00:00
-- url     : https://prove2.me/submissions/982bba04-2623-4cb6-bb65-6f5b4e366eb4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_17.hex_02.Thm_RH1E6S01_part_056_0
import Theorems.hex_f7.hex_c3.Thm_RH1E6S01_part_056_1
import Theorems.hex_a1.hex_a3.Thm_RH1E6S01_part_056_2
import Theorems.hex_4f.hex_9e.Thm_RH1E6S01_part_056_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_056 : RS5.BandZeros ((12129715754 : ℝ) / 65536) ((12170363671 : ℝ) / 65536) 1016 := by
  have g0 := part_056_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_056_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_056_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_056_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12129715754 : ℝ) / 65536) ((12170363671 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_056 <;> assumption
