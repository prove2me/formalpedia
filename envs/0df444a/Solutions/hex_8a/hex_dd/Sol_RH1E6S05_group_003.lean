-- Prove2me | solution 1 for RH1E6S05.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:20:45.843894+00:00
-- url     : https://prove2.me/submissions/831e3a51-5afa-4a98-8723-a8327c8df903

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cc.hex_da.Thm_RH1E6S05_part_003_0
import Theorems.hex_d8.hex_2b.Thm_RH1E6S05_part_003_1
import Theorems.hex_bc.hex_c4.Thm_RH1E6S05_part_003_2
import Theorems.hex_0a.hex_56.Thm_RH1E6S05_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_003 : RS5.BandZeros ((23052427910 : ℝ) / 65536) ((23090682371 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23052427910 : ℝ) / 65536) ((23090682371 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_003 <;> assumption
