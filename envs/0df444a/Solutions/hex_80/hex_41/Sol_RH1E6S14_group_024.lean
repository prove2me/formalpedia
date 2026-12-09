-- Prove2me | solution 1 for RH1E6S14.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:07:59.601502+00:00
-- url     : https://prove2.me/submissions/30b291b0-bdfc-486b-8c22-86d20f7f6e57

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_93.hex_a8.Thm_RH1E6S14_part_024_0
import Theorems.hex_6f.hex_a3.Thm_RH1E6S14_part_024_1
import Theorems.hex_c3.hex_29.Thm_RH1E6S14_part_024_2
import Theorems.hex_2c.hex_cd.Thm_RH1E6S14_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_024 : RS5.BandZeros ((53282421300 : ℝ) / 65536) ((53317946620 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53282421300 : ℝ) / 65536) ((53317946620 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_024 <;> assumption
