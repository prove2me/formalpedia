-- Prove2me | solution 1 for RH1E6S15.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:03:15.670588+00:00
-- url     : https://prove2.me/submissions/7e8ca70d-88ce-4d6e-aaac-4ed96100cd21

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ee.hex_4a.Thm_RH1E6S15_part_079_0
import Theorems.hex_af.hex_e7.Thm_RH1E6S15_part_079_1
import Theorems.hex_2c.hex_06.Thm_RH1E6S15_part_079_2
import Theorems.hex_0e.hex_ae.Thm_RH1E6S15_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_079 : RS5.BandZeros ((58497061687 : ℝ) / 65536) ((58532333701 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58497061687 : ℝ) / 65536) ((58532333701 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_079 <;> assumption
