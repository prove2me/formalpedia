-- Prove2me | solution 1 for RH1E6S01.group_015
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:00:49.313632+00:00
-- url     : https://prove2.me/submissions/039730f4-87c5-4185-8b3c-81c968367aa0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_62.hex_68.Thm_RH1E6S01_part_015_0
import Theorems.hex_35.hex_fd.Thm_RH1E6S01_part_015_1
import Theorems.hex_e8.hex_58.Thm_RH1E6S01_part_015_2
import Theorems.hex_02.hex_4e.Thm_RH1E6S01_part_015_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_015 : RS5.BandZeros ((10451032180 : ℝ) / 65536) ((10492265664 : ℝ) / 65536) 1016 := by
  have g0 := part_015_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_015_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_015_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_015_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10451032180 : ℝ) / 65536) ((10492265664 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_015 <;> assumption
