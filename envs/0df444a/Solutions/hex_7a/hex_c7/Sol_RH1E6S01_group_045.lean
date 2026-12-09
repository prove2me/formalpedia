-- Prove2me | solution 1 for RH1E6S01.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:02:13.736515+00:00
-- url     : https://prove2.me/submissions/55c90b3f-789e-43dc-8d35-23e8672d9218

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6f.hex_7e.Thm_RH1E6S01_part_045_0
import Theorems.hex_14.hex_ea.Thm_RH1E6S01_part_045_1
import Theorems.hex_13.hex_94.Thm_RH1E6S01_part_045_2
import Theorems.hex_c2.hex_ec.Thm_RH1E6S01_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_045 : RS5.BandZeros ((11681691821 : ℝ) / 65536) ((11722478600 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11681691821 : ℝ) / 65536) ((11722478600 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_045 <;> assumption
