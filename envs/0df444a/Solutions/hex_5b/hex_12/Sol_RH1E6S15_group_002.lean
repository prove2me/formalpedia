-- Prove2me | solution 1 for RH1E6S15.group_002
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:07:44.118087+00:00
-- url     : https://prove2.me/submissions/50314d5f-0c7a-4059-9618-97d2b7cf1e03

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b5.hex_a1.Thm_RH1E6S15_part_002_0
import Theorems.hex_2c.hex_8e.Thm_RH1E6S15_part_002_1
import Theorems.hex_35.hex_70.Thm_RH1E6S15_part_002_2
import Theorems.hex_a1.hex_fa.Thm_RH1E6S15_part_002_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_002 : RS5.BandZeros ((55776385593 : ℝ) / 65536) ((55811776171 : ℝ) / 65536) 1016 := by
  have g0 := part_002_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_002_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_002_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_002_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((55776385593 : ℝ) / 65536) ((55811776171 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_002 <;> assumption
