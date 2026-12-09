-- Prove2me | solution 1 for RH1E6S05.group_013
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:45:50.182986+00:00
-- url     : https://prove2.me/submissions/7a01b6e1-ba18-4afe-9f64-564b9261087c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_04.hex_ce.Thm_RH1E6S05_part_013_0
import Theorems.hex_f5.hex_88.Thm_RH1E6S05_part_013_1
import Theorems.hex_79.hex_b1.Thm_RH1E6S05_part_013_2
import Theorems.hex_b1.hex_e5.Thm_RH1E6S05_part_013_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_013 : RS5.BandZeros ((23434807213 : ℝ) / 65536) ((23473013653 : ℝ) / 65536) 1016 := by
  have g0 := part_013_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_013_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_013_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_013_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23434807213 : ℝ) / 65536) ((23473013653 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_013 <;> assumption
