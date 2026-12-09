-- Prove2me | solution 1 for RH1E6S03.group_034
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:37:44.048548+00:00
-- url     : https://prove2.me/submissions/437c4a2a-6bc1-4eac-a2b9-f472fbf651e1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_fd.hex_7c.Thm_RH1E6S03_part_034_0
import Theorems.hex_f2.hex_d2.Thm_RH1E6S03_part_034_1
import Theorems.hex_64.hex_f9.Thm_RH1E6S03_part_034_2
import Theorems.hex_b3.hex_1e.Thm_RH1E6S03_part_034_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_034 : RS5.BandZeros ((17721988617 : ℝ) / 65536) ((17761184797 : ℝ) / 65536) 1016 := by
  have g0 := part_034_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_034_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_034_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_034_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17721988617 : ℝ) / 65536) ((17761184797 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_034 <;> assumption
