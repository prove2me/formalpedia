-- Prove2me | solution 1 for RH1E6S08.group_025
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:15:08.827621+00:00
-- url     : https://prove2.me/submissions/99bb32ee-ace7-4a84-b65a-49618139d759

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8f.hex_f7.Thm_RH1E6S08_part_025_0
import Theorems.hex_f1.hex_af.Thm_RH1E6S08_part_025_1
import Theorems.hex_8c.hex_02.Thm_RH1E6S08_part_025_2
import Theorems.hex_a7.hex_10.Thm_RH1E6S08_part_025_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_025 : RS5.BandZeros ((33693738179 : ℝ) / 65536) ((33730714410 : ℝ) / 65536) 1016 := by
  have g0 := part_025_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_025_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_025_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_025_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33693738179 : ℝ) / 65536) ((33730714410 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_025 <;> assumption
