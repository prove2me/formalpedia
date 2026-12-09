-- Prove2me | solution 1 for RH1E6S10.group_087
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:06:33.738717+00:00
-- url     : https://prove2.me/submissions/4eb6a89f-e30b-4abf-b369-424806d6455d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_16.hex_bf.Thm_RH1E6S10_part_087_0
import Theorems.hex_0f.hex_6b.Thm_RH1E6S10_part_087_1
import Theorems.hex_18.hex_6a.Thm_RH1E6S10_part_087_2
import Theorems.hex_aa.hex_7b.Thm_RH1E6S10_part_087_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_087 : RS5.BandZeros ((42484981114 : ℝ) / 65536) ((42521219947 : ℝ) / 65536) 1016 := by
  have g0 := part_087_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_087_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_087_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_087_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42484981114 : ℝ) / 65536) ((42521219947 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_087 <;> assumption
