-- Prove2me | solution 1 for RH1E6S02.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:40:19.119106+00:00
-- url     : https://prove2.me/submissions/bedb50f2-de11-4ba9-906d-8bcf212f87b4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_11.hex_18.Thm_RH1E6S02_part_068_0
import Theorems.hex_8b.hex_c3.Thm_RH1E6S02_part_068_1
import Theorems.hex_b7.hex_69.Thm_RH1E6S02_part_068_2
import Theorems.hex_76.hex_b4.Thm_RH1E6S02_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_068 : RS5.BandZeros ((15825568833 : ℝ) / 65536) ((15865198998 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15825568833 : ℝ) / 65536) ((15865198998 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_068 <;> assumption
