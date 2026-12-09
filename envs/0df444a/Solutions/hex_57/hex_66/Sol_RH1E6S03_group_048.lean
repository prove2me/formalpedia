-- Prove2me | solution 1 for RH1E6S03.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:09:34.540453+00:00
-- url     : https://prove2.me/submissions/82d5ff95-b621-499d-8d7a-70bcfc621fce

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ea.hex_77.Thm_RH1E6S03_part_048_0
import Theorems.hex_30.hex_c3.Thm_RH1E6S03_part_048_1
import Theorems.hex_8a.hex_05.Thm_RH1E6S03_part_048_2
import Theorems.hex_3b.hex_45.Thm_RH1E6S03_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_048 : RS5.BandZeros ((18270130977 : ℝ) / 65536) ((18309244574 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18270130977 : ℝ) / 65536) ((18309244574 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_048 <;> assumption
