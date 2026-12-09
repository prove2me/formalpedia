-- Prove2me | solution 1 for RH1E6S17.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:48:06.437807+00:00
-- url     : https://prove2.me/submissions/764af5f8-5920-4adb-9224-c88797ec0d28

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_06.hex_a3.Thm_RH1E6S17_part_054_0
import Theorems.hex_95.hex_01.Thm_RH1E6S17_part_054_1
import Theorems.hex_69.hex_79.Thm_RH1E6S17_part_054_2
import Theorems.hex_b1.hex_d4.Thm_RH1E6S17_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_054 : RS5.BandZeros ((64151071716 : ℝ) / 65536) ((64186062020 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64151071716 : ℝ) / 65536) ((64186062020 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_054 <;> assumption
