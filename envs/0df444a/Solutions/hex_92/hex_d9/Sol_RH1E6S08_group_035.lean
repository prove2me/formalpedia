-- Prove2me | solution 1 for RH1E6S08.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:54:25.338736+00:00
-- url     : https://prove2.me/submissions/04deeea5-ec99-49fd-95b6-93ca468d3ed0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cf.hex_1c.Thm_RH1E6S08_part_035_0
import Theorems.hex_67.hex_61.Thm_RH1E6S08_part_035_1
import Theorems.hex_50.hex_cc.Thm_RH1E6S08_part_035_2
import Theorems.hex_5a.hex_47.Thm_RH1E6S08_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_035 : RS5.BandZeros ((34063382939 : ℝ) / 65536) ((34100326770 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34063382939 : ℝ) / 65536) ((34100326770 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_035 <;> assumption
