-- Prove2me | solution 1 for RH1E6S10.group_026
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T22:40:03.12901+00:00
-- url     : https://prove2.me/submissions/3b6fbd0a-1447-4d1b-acfe-1bc2ddad7f68

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_46.hex_54.Thm_RH1E6S10_part_026_0
import Theorems.hex_b4.hex_c8.Thm_RH1E6S10_part_026_1
import Theorems.hex_ad.hex_72.Thm_RH1E6S10_part_026_2
import Theorems.hex_98.hex_e6.Thm_RH1E6S10_part_026_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_026 : RS5.BandZeros ((40269227245 : ℝ) / 65536) ((40305661792 : ℝ) / 65536) 1016 := by
  have g0 := part_026_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_026_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_026_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_026_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40269227245 : ℝ) / 65536) ((40305661792 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_026 <;> assumption
