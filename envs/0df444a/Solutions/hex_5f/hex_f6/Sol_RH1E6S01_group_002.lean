-- Prove2me | solution 1 for RH1E6S01.group_002
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:34:49.927388+00:00
-- url     : https://prove2.me/submissions/1a13d476-db7f-437f-95ca-352d1ffe2510

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_07.hex_23.Thm_RH1E6S01_part_002_0
import Theorems.hex_75.hex_89.Thm_RH1E6S01_part_002_1
import Theorems.hex_69.hex_38.Thm_RH1E6S01_part_002_2
import Theorems.hex_50.hex_7d.Thm_RH1E6S01_part_002_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_002 : RS5.BandZeros ((9913352710 : ℝ) / 65536) ((9954832136 : ℝ) / 65536) 1016 := by
  have g0 := part_002_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_002_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_002_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_002_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((9913352710 : ℝ) / 65536) ((9954832136 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_002 <;> assumption
