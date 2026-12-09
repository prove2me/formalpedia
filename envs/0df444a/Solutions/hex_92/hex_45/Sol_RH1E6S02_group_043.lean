-- Prove2me | solution 1 for RH1E6S02.group_043
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:46:39.985699+00:00
-- url     : https://prove2.me/submissions/81a31645-f2b7-4263-b6e2-60694e847a26

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_56.hex_c7.Thm_RH1E6S02_part_043_0
import Theorems.hex_5e.hex_7e.Thm_RH1E6S02_part_043_1
import Theorems.hex_b0.hex_fd.Thm_RH1E6S02_part_043_2
import Theorems.hex_c9.hex_bc.Thm_RH1E6S02_part_043_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_043 : RS5.BandZeros ((14831802613 : ℝ) / 65536) ((14871661904 : ℝ) / 65536) 1016 := by
  have g0 := part_043_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_043_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_043_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_043_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14831802613 : ℝ) / 65536) ((14871661904 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_043 <;> assumption
