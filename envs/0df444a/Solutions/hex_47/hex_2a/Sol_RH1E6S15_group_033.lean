-- Prove2me | solution 1 for RH1E6S15.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:59:54.579809+00:00
-- url     : https://prove2.me/submissions/75e1a5d9-b02b-4de0-8c7a-5d13cafd9c7b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ec.hex_e1.Thm_RH1E6S15_part_033_0
import Theorems.hex_67.hex_52.Thm_RH1E6S15_part_033_1
import Theorems.hex_27.hex_12.Thm_RH1E6S15_part_033_2
import Theorems.hex_eb.hex_dc.Thm_RH1E6S15_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_033 : RS5.BandZeros ((56873034467 : ℝ) / 65536) ((56908376493 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56873034467 : ℝ) / 65536) ((56908376493 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_033 <;> assumption
