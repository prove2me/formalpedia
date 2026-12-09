-- Prove2me | solution 1 for RH1E6S04.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:00:22.839732+00:00
-- url     : https://prove2.me/submissions/115ebe84-e905-40bb-b040-fffe22e9183c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_67.hex_f7.Thm_RH1E6S04_part_039_0
import Theorems.hex_df.hex_f4.Thm_RH1E6S04_part_039_1
import Theorems.hex_df.hex_b7.Thm_RH1E6S04_part_039_2
import Theorems.hex_9d.hex_78.Thm_RH1E6S04_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_039 : RS5.BandZeros ((21170003747 : ℝ) / 65536) ((21208577285 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21170003747 : ℝ) / 65536) ((21208577285 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_039 <;> assumption
