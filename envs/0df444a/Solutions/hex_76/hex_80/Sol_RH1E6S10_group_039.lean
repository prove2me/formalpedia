-- Prove2me | solution 1 for RH1E6S10.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:54:51.143635+00:00
-- url     : https://prove2.me/submissions/eb3d51c5-e127-4de4-adc9-8ddb3eb52d8a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b8.hex_fc.Thm_RH1E6S10_part_039_0
import Theorems.hex_b8.hex_f3.Thm_RH1E6S10_part_039_1
import Theorems.hex_9e.hex_c0.Thm_RH1E6S10_part_039_2
import Theorems.hex_ce.hex_fd.Thm_RH1E6S10_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_039 : RS5.BandZeros ((40742322602 : ℝ) / 65536) ((40778693323 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40742322602 : ℝ) / 65536) ((40778693323 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_039 <;> assumption
