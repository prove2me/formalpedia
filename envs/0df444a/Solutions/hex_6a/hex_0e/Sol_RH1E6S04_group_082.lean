-- Prove2me | solution 1 for RH1E6S04.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:08:05.04219+00:00
-- url     : https://prove2.me/submissions/993b1485-0566-4056-861b-6f329f7ddb1b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_20.hex_24.Thm_RH1E6S04_part_082_0
import Theorems.hex_9a.hex_4f.Thm_RH1E6S04_part_082_1
import Theorems.hex_f7.hex_c7.Thm_RH1E6S04_part_082_2
import Theorems.hex_e1.hex_db.Thm_RH1E6S04_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_082 : RS5.BandZeros ((22822609111 : ℝ) / 65536) ((22860908051 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22822609111 : ℝ) / 65536) ((22860908051 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_082 <;> assumption
