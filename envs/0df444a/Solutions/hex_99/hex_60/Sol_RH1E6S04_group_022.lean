-- Prove2me | solution 1 for RH1E6S04.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:20:29.852646+00:00
-- url     : https://prove2.me/submissions/7b8bda10-d391-4c66-b7bc-7921d67967a8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_0f.Thm_RH1E6S04_part_022_0
import Theorems.hex_1f.hex_3a.Thm_RH1E6S04_part_022_1
import Theorems.hex_8a.hex_5e.Thm_RH1E6S04_part_022_2
import Theorems.hex_1e.hex_7e.Thm_RH1E6S04_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_022 : RS5.BandZeros ((20513420890 : ℝ) / 65536) ((20552087632 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20513420890 : ℝ) / 65536) ((20552087632 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_022 <;> assumption
