-- Prove2me | solution 1 for RH1E6S05.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T13:01:05.859529+00:00
-- url     : https://prove2.me/submissions/771b51a1-4620-4641-a81e-fd5ce6f1c6cb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6a.hex_2d.Thm_RH1E6S05_part_019_0
import Theorems.hex_b9.hex_7c.Thm_RH1E6S05_part_019_1
import Theorems.hex_e5.hex_a1.Thm_RH1E6S05_part_019_2
import Theorems.hex_18.hex_85.Thm_RH1E6S05_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_019 : RS5.BandZeros ((23663960917 : ℝ) / 65536) ((23702142857 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23663960917 : ℝ) / 65536) ((23702142857 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_019 <;> assumption
