-- Prove2me | solution 1 for RH1E6S15.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:00:44.036304+00:00
-- url     : https://prove2.me/submissions/cb928cfd-d9af-4666-afe2-3f593df1a926

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_51.hex_43.Thm_RH1E6S15_part_017_0
import Theorems.hex_d6.hex_29.Thm_RH1E6S15_part_017_1
import Theorems.hex_a7.hex_a5.Thm_RH1E6S15_part_017_2
import Theorems.hex_e0.hex_1a.Thm_RH1E6S15_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_017 : RS5.BandZeros ((56307247615 : ℝ) / 65536) ((56342620561 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56307247615 : ℝ) / 65536) ((56342620561 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_017 <;> assumption
