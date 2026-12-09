-- Prove2me | solution 1 for RH1E6S06.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:21:54.243825+00:00
-- url     : https://prove2.me/submissions/a956c811-64a0-4919-a091-924eca86d8a7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a5.hex_35.Thm_RH1E6S06_part_024_0
import Theorems.hex_a3.hex_b8.Thm_RH1E6S06_part_024_1
import Theorems.hex_e4.hex_59.Thm_RH1E6S06_part_024_2
import Theorems.hex_96.hex_ef.Thm_RH1E6S06_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_024 : RS5.BandZeros ((27120726391 : ℝ) / 65536) ((27158448467 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27120726391 : ℝ) / 65536) ((27158448467 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_024 <;> assumption
