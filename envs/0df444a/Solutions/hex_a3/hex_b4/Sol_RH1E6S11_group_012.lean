-- Prove2me | solution 1 for RH1E6S11.group_012
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:51:35.849124+00:00
-- url     : https://prove2.me/submissions/72124156-e303-4596-bd4e-ab74ba44c9a2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_14.hex_88.Thm_RH1E6S11_part_012_0
import Theorems.hex_72.hex_06.Thm_RH1E6S11_part_012_1
import Theorems.hex_5d.hex_91.Thm_RH1E6S11_part_012_2
import Theorems.hex_25.hex_39.Thm_RH1E6S11_part_012_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_012 : RS5.BandZeros ((43032987212 : ℝ) / 65536) ((43069194784 : ℝ) / 65536) 1016 := by
  have g0 := part_012_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_012_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_012_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_012_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43032987212 : ℝ) / 65536) ((43069194784 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_012 <;> assumption
