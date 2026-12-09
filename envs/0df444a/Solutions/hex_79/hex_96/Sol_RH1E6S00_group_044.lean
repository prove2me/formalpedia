-- Prove2me | solution 1 for RH1E6S00.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:24:17.744958+00:00
-- url     : https://prove2.me/submissions/b6c41fe5-e552-40e6-92ef-e44d520d540c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9a.hex_65.Thm_RH1E6S00_part_044_0
import Theorems.hex_fa.hex_2c.Thm_RH1E6S00_part_044_1
import Theorems.hex_58.hex_cd.Thm_RH1E6S00_part_044_2
import Theorems.hex_57.hex_c5.Thm_RH1E6S00_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_044 : RS5.BandZeros ((8430783601 : ℝ) / 65536) ((8472906946 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8430783601 : ℝ) / 65536) ((8472906946 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_044 <;> assumption
