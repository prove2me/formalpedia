-- Prove2me | solution 1 for RH1E6S03.group_032
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:32:49.951042+00:00
-- url     : https://prove2.me/submissions/0b6ab61b-6d19-4959-a1b9-6185388cfd8d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_46.hex_42.Thm_RH1E6S03_part_032_0
import Theorems.hex_48.hex_bc.Thm_RH1E6S03_part_032_1
import Theorems.hex_44.hex_cf.Thm_RH1E6S03_part_032_2
import Theorems.hex_25.hex_14.Thm_RH1E6S03_part_032_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_032 : RS5.BandZeros ((17643542897 : ℝ) / 65536) ((17682765010 : ℝ) / 65536) 1016 := by
  have g0 := part_032_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_032_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_032_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_032_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17643542897 : ℝ) / 65536) ((17682765010 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_032 <;> assumption
