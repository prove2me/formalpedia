-- Prove2me | solution 1 for RH1E6S02.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:17:42.980395+00:00
-- url     : https://prove2.me/submissions/f6945964-928f-467d-b13c-1ba462a64e19

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4c.hex_79.Thm_RH1E6S02_part_001_0
import Theorems.hex_ca.hex_3c.Thm_RH1E6S02_part_001_1
import Theorems.hex_4f.hex_db.Thm_RH1E6S02_part_001_2
import Theorems.hex_0c.hex_6c.Thm_RH1E6S02_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_001 : RS5.BandZeros ((13147549066 : ℝ) / 65536) ((13187905965 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13147549066 : ℝ) / 65536) ((13187905965 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_001 <;> assumption
