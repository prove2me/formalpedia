-- Prove2me | solution 1 for RH1E6S01.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:50:25.158119+00:00
-- url     : https://prove2.me/submissions/7048a136-ef29-4d24-a85b-2791119ad0b5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d9.hex_73.Thm_RH1E6S01_part_039_0
import Theorems.hex_18.hex_ef.Thm_RH1E6S01_part_039_1
import Theorems.hex_65.hex_89.Thm_RH1E6S01_part_039_2
import Theorems.hex_22.hex_11.Thm_RH1E6S01_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_039 : RS5.BandZeros ((11436606716 : ℝ) / 65536) ((11477508013 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11436606716 : ℝ) / 65536) ((11477508013 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_039 <;> assumption
