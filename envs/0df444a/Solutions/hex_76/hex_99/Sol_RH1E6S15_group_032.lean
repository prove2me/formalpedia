-- Prove2me | solution 1 for RH1E6S15.group_032
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:56:55.064611+00:00
-- url     : https://prove2.me/submissions/732f9ee4-5e9d-4eaa-903d-0432b58fa16d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_99.Thm_RH1E6S15_part_032_0
import Theorems.hex_9b.hex_99.Thm_RH1E6S15_part_032_1
import Theorems.hex_8f.hex_8e.Thm_RH1E6S15_part_032_2
import Theorems.hex_d8.hex_b7.Thm_RH1E6S15_part_032_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_032 : RS5.BandZeros ((56837683891 : ℝ) / 65536) ((56873034467 : ℝ) / 65536) 1016 := by
  have g0 := part_032_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_032_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_032_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_032_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56837683891 : ℝ) / 65536) ((56873034467 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_032 <;> assumption
