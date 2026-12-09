-- Prove2me | solution 1 for RH1E6S11.group_020
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:08:20.022525+00:00
-- url     : https://prove2.me/submissions/62ae92d8-3ed1-4b96-b0eb-a8ae3c56ecd0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cb.hex_7d.Thm_RH1E6S11_part_020_0
import Theorems.hex_c2.hex_b1.Thm_RH1E6S11_part_020_1
import Theorems.hex_e9.hex_dc.Thm_RH1E6S11_part_020_2
import Theorems.hex_64.hex_62.Thm_RH1E6S11_part_020_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_020 : RS5.BandZeros ((43322502992 : ℝ) / 65536) ((43358680678 : ℝ) / 65536) 1016 := by
  have g0 := part_020_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_020_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_020_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_020_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43322502992 : ℝ) / 65536) ((43358680678 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_020 <;> assumption
