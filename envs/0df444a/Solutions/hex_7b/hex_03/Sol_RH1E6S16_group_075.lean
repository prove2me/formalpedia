-- Prove2me | solution 1 for RH1E6S16.group_075
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:43:46.550265+00:00
-- url     : https://prove2.me/submissions/08a24a2d-a6bc-471f-acb7-c41b67b7a19b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_06.hex_19.Thm_RH1E6S16_part_075_0
import Theorems.hex_fa.hex_5b.Thm_RH1E6S16_part_075_1
import Theorems.hex_63.hex_2a.Thm_RH1E6S16_part_075_2
import Theorems.hex_ce.hex_df.Thm_RH1E6S16_part_075_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_075 : RS5.BandZeros ((61620380735 : ℝ) / 65536) ((61655499296 : ℝ) / 65536) 1016 := by
  have g0 := part_075_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_075_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_075_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_075_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61620380735 : ℝ) / 65536) ((61655499296 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_075 <;> assumption
