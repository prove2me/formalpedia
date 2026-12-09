-- Prove2me | solution 1 for RH1E6S14.group_087
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:40:07.988062+00:00
-- url     : https://prove2.me/submissions/23330f0e-19f6-44df-a567-28c3c045ad98

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ff.hex_de.Thm_RH1E6S14_part_087_0
import Theorems.hex_dc.hex_fc.Thm_RH1E6S14_part_087_1
import Theorems.hex_6a.hex_70.Thm_RH1E6S14_part_087_2
import Theorems.hex_f8.hex_ff.Thm_RH1E6S14_part_087_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_087 : RS5.BandZeros ((55517680653 : ℝ) / 65536) ((55553111491 : ℝ) / 65536) 1016 := by
  have g0 := part_087_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_087_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_087_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_087_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55517680653 : ℝ) / 65536) ((55553111491 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_087 <;> assumption
