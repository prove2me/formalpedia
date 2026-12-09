-- Prove2me | solution 1 for RH1E6S05.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:38:16.598841+00:00
-- url     : https://prove2.me/submissions/7542f79c-ddab-4ede-b9e4-0608189872c7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_89.hex_3f.Thm_RH1E6S05_part_010_0
import Theorems.hex_9b.hex_b1.Thm_RH1E6S05_part_010_1
import Theorems.hex_72.hex_57.Thm_RH1E6S05_part_010_2
import Theorems.hex_85.hex_54.Thm_RH1E6S05_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_010 : RS5.BandZeros ((23320163114 : ℝ) / 65536) ((23358377252 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23320163114 : ℝ) / 65536) ((23358377252 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_010 <;> assumption
