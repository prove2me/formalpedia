-- Prove2me | solution 1 for RH1E6S11.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:33:51.085196+00:00
-- url     : https://prove2.me/submissions/c6f9ed9e-8980-41ca-85f7-f6a5e7a33059

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3b.hex_60.Thm_RH1E6S11_part_029_0
import Theorems.hex_f1.hex_89.Thm_RH1E6S11_part_029_1
import Theorems.hex_1d.hex_4e.Thm_RH1E6S11_part_029_2
import Theorems.hex_bb.hex_5a.Thm_RH1E6S11_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_029 : RS5.BandZeros ((43648008435 : ℝ) / 65536) ((43684171624 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43648008435 : ℝ) / 65536) ((43684171624 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_029 <;> assumption
