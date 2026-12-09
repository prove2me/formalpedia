-- Prove2me | solution 1 for RH1E6S01.group_061
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:37:04.297639+00:00
-- url     : https://prove2.me/submissions/9e4dcef7-b999-4a9b-b0d9-034ed0f7771f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_16.hex_45.Thm_RH1E6S01_part_061_0
import Theorems.hex_ce.hex_94.Thm_RH1E6S01_part_061_1
import Theorems.hex_77.hex_e7.Thm_RH1E6S01_part_061_2
import Theorems.hex_cd.hex_63.Thm_RH1E6S01_part_061_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_061 : RS5.BandZeros ((12332814074 : ℝ) / 65536) ((12373406620 : ℝ) / 65536) 1016 := by
  have g0 := part_061_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_061_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_061_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_061_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12332814074 : ℝ) / 65536) ((12373406620 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_061 <;> assumption
