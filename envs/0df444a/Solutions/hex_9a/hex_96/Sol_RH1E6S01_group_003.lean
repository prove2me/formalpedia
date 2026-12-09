-- Prove2me | solution 1 for RH1E6S01.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:37:10.501005+00:00
-- url     : https://prove2.me/submissions/cc594400-9d0f-4a60-bf0d-b19c9ef54489

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_db.hex_28.Thm_RH1E6S01_part_003_0
import Theorems.hex_54.hex_f6.Thm_RH1E6S01_part_003_1
import Theorems.hex_36.hex_06.Thm_RH1E6S01_part_003_2
import Theorems.hex_0b.hex_3f.Thm_RH1E6S01_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_003 : RS5.BandZeros ((9954832136 : ℝ) / 65536) ((9996243468 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((9954832136 : ℝ) / 65536) ((9996243468 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_003 <;> assumption
