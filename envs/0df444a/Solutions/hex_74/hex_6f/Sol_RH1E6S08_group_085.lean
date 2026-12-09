-- Prove2me | solution 1 for RH1E6S08.group_085
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:14:13.247018+00:00
-- url     : https://prove2.me/submissions/ccceac0b-4181-47bb-8682-6c8c063b8f2b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_57.hex_e6.Thm_RH1E6S08_part_085_0
import Theorems.hex_98.hex_c6.Thm_RH1E6S08_part_085_1
import Theorems.hex_fa.hex_36.Thm_RH1E6S08_part_085_2
import Theorems.hex_67.hex_0e.Thm_RH1E6S08_part_085_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_085 : RS5.BandZeros ((35906410538 : ℝ) / 65536) ((35943190002 : ℝ) / 65536) 1016 := by
  have g0 := part_085_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_085_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_085_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_085_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35906410538 : ℝ) / 65536) ((35943190002 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_085 <;> assumption
