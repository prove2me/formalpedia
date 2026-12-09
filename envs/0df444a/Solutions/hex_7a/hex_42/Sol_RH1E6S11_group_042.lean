-- Prove2me | solution 1 for RH1E6S11.group_042
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:10:39.346544+00:00
-- url     : https://prove2.me/submissions/895b40aa-63b1-4183-bd6c-a90a9885474f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_31.hex_99.Thm_RH1E6S11_part_042_0
import Theorems.hex_c4.hex_ac.Thm_RH1E6S11_part_042_1
import Theorems.hex_a5.hex_99.Thm_RH1E6S11_part_042_2
import Theorems.hex_02.hex_1d.Thm_RH1E6S11_part_042_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_042 : RS5.BandZeros ((44117831125 : ℝ) / 65536) ((44153943126 : ℝ) / 65536) 1016 := by
  have g0 := part_042_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_042_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_042_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_042_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44117831125 : ℝ) / 65536) ((44153943126 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_042 <;> assumption
