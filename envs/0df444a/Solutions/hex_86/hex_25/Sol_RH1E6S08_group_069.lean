-- Prove2me | solution 1 for RH1E6S08.group_069
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:25:12.233568+00:00
-- url     : https://prove2.me/submissions/e8efa090-045c-48e7-b1a2-288755bfe283

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7c.hex_14.Thm_RH1E6S08_part_069_0
import Theorems.hex_65.hex_ed.Thm_RH1E6S08_part_069_1
import Theorems.hex_26.hex_56.Thm_RH1E6S08_part_069_2
import Theorems.hex_2b.hex_71.Thm_RH1E6S08_part_069_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_069 : RS5.BandZeros ((35317574993 : ℝ) / 65536) ((35354408782 : ℝ) / 65536) 1016 := by
  have g0 := part_069_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_069_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_069_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_069_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35317574993 : ℝ) / 65536) ((35354408782 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_069 <;> assumption
