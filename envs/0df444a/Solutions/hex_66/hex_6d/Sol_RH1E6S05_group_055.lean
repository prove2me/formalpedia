-- Prove2me | solution 1 for RH1E6S05.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:46:51.356783+00:00
-- url     : https://prove2.me/submissions/2baf1af7-1fbe-4bb9-9377-56abc3153bc9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dd.hex_cf.Thm_RH1E6S05_part_055_0
import Theorems.hex_5a.hex_a6.Thm_RH1E6S05_part_055_1
import Theorems.hex_fe.hex_c7.Thm_RH1E6S05_part_055_2
import Theorems.hex_35.hex_08.Thm_RH1E6S05_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_055 : RS5.BandZeros ((25034728340 : ℝ) / 65536) ((25072705927 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25034728340 : ℝ) / 65536) ((25072705927 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_055 <;> assumption
