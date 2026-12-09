-- Prove2me | solution 1 for RH1E6S01.group_025
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:22:04.31247+00:00
-- url     : https://prove2.me/submissions/ce901a26-243f-4ce8-a941-d3f096f6b8df

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_85.hex_a1.Thm_RH1E6S01_part_025_0
import Theorems.hex_f5.hex_cd.Thm_RH1E6S01_part_025_1
import Theorems.hex_5c.hex_e1.Thm_RH1E6S01_part_025_2
import Theorems.hex_79.hex_8e.Thm_RH1E6S01_part_025_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_025 : RS5.BandZeros ((10862749128 : ℝ) / 65536) ((10903836582 : ℝ) / 65536) 1016 := by
  have g0 := part_025_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_025_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_025_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_025_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10862749128 : ℝ) / 65536) ((10903836582 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_025 <;> assumption
