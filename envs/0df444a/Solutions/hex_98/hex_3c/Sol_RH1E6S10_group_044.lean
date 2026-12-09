-- Prove2me | solution 1 for RH1E6S10.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:05:44.732186+00:00
-- url     : https://prove2.me/submissions/358deb5c-a427-4ae3-82c6-27234b069a01

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_30.hex_f3.Thm_RH1E6S10_part_044_0
import Theorems.hex_7a.hex_50.Thm_RH1E6S10_part_044_1
import Theorems.hex_a1.hex_54.Thm_RH1E6S10_part_044_2
import Theorems.hex_40.hex_d0.Thm_RH1E6S10_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_044 : RS5.BandZeros ((40924148044 : ℝ) / 65536) ((40960504699 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40924148044 : ℝ) / 65536) ((40960504699 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_044 <;> assumption
