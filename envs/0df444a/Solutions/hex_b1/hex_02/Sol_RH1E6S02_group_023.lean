-- Prove2me | solution 1 for RH1E6S02.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:05:33.127836+00:00
-- url     : https://prove2.me/submissions/fbd6be21-5d96-40f9-84a1-8def657a6ade

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b3.hex_0c.Thm_RH1E6S02_part_023_0
import Theorems.hex_c5.hex_ef.Thm_RH1E6S02_part_023_1
import Theorems.hex_58.hex_56.Thm_RH1E6S02_part_023_2
import Theorems.hex_4f.hex_84.Thm_RH1E6S02_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_023 : RS5.BandZeros ((14032184216 : ℝ) / 65536) ((14072286259 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14032184216 : ℝ) / 65536) ((14072286259 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_023 <;> assumption
