-- Prove2me | solution 1 for RH1E6S06.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:11:35.809658+00:00
-- url     : https://prove2.me/submissions/0e0e9efa-e57b-4736-8843-b7e74921d8b7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b1.hex_5d.Thm_RH1E6S06_part_019_0
import Theorems.hex_33.hex_42.Thm_RH1E6S06_part_019_1
import Theorems.hex_2e.hex_f2.Thm_RH1E6S06_part_019_2
import Theorems.hex_13.hex_05.Thm_RH1E6S06_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_019 : RS5.BandZeros ((26932154537 : ℝ) / 65536) ((26969860464 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26932154537 : ℝ) / 65536) ((26969860464 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_019 <;> assumption
