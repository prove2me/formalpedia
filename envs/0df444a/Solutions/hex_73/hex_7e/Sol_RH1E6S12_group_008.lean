-- Prove2me | solution 1 for RH1E6S12.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:02:46.044225+00:00
-- url     : https://prove2.me/submissions/214c278a-6ede-4d73-a15d-4885d1175157

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_50.hex_b0.Thm_RH1E6S12_part_008_0
import Theorems.hex_60.hex_c6.Thm_RH1E6S12_part_008_1
import Theorems.hex_c8.hex_d5.Thm_RH1E6S12_part_008_2
import Theorems.hex_13.hex_d4.Thm_RH1E6S12_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_008 : RS5.BandZeros ((46163146075 : ℝ) / 65536) ((46199117005 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46163146075 : ℝ) / 65536) ((46199117005 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_008 <;> assumption
