-- Prove2me | solution 1 for RH1E6S02.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T05:21:15.675225+00:00
-- url     : https://prove2.me/submissions/fd8f8ba0-0fa0-4007-a743-b0639b548e63

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_36.hex_dd.Thm_RH1E6S02_part_081_0
import Theorems.hex_33.hex_f1.Thm_RH1E6S02_part_081_1
import Theorems.hex_e0.hex_85.Thm_RH1E6S02_part_081_2
import Theorems.hex_e8.hex_bd.Thm_RH1E6S02_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_081 : RS5.BandZeros ((16339983441 : ℝ) / 65536) ((16379475136 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((16339983441 : ℝ) / 65536) ((16379475136 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_081 <;> assumption
