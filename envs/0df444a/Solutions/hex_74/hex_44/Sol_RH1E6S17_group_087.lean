-- Prove2me | solution 1 for RH1E6S17.group_087
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:40:37.775719+00:00
-- url     : https://prove2.me/submissions/97d29cc1-82d6-48bf-8dcc-ed5a680c9448

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_fc.hex_6d.Thm_RH1E6S17_part_087_0
import Theorems.hex_31.hex_39.Thm_RH1E6S17_part_087_1
import Theorems.hex_05.hex_e0.Thm_RH1E6S17_part_087_2
import Theorems.hex_ed.hex_35.Thm_RH1E6S17_part_087_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_087 : RS5.BandZeros ((65304915358 : ℝ) / 65536) ((65339862183 : ℝ) / 65536) 1016 := by
  have g0 := part_087_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_087_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_087_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_087_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65304915358 : ℝ) / 65536) ((65339862183 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_087 <;> assumption
