-- Prove2me | solution 1 for RH1E6S07.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:07:28.329532+00:00
-- url     : https://prove2.me/submissions/725e71c2-0274-4bc8-bae2-70fa9da6d7ff

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_58.hex_06.Thm_RH1E6S07_part_022_0
import Theorems.hex_7a.hex_69.Thm_RH1E6S07_part_022_1
import Theorems.hex_d0.hex_2e.Thm_RH1E6S07_part_022_2
import Theorems.hex_a2.hex_dd.Thm_RH1E6S07_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_022 : RS5.BandZeros ((30313515445 : ℝ) / 65536) ((30350824852 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30313515445 : ℝ) / 65536) ((30350824852 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_022 <;> assumption
