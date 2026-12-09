-- Prove2me | solution 1 for RH1E6S11.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:15:02.356295+00:00
-- url     : https://prove2.me/submissions/8dd8d231-06ba-4dff-99d0-eb63814ffaf9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_69.hex_b9.Thm_RH1E6S11_part_001_0
import Theorems.hex_e7.hex_8c.Thm_RH1E6S11_part_001_1
import Theorems.hex_b5.hex_7d.Thm_RH1E6S11_part_001_2
import Theorems.hex_5c.hex_26.Thm_RH1E6S11_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_001 : RS5.BandZeros ((42634627367 : ℝ) / 65536) ((42670855171 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42634627367 : ℝ) / 65536) ((42670855171 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_001 <;> assumption
