-- Prove2me | solution 1 for RH1E6S12.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:43:02.402022+00:00
-- url     : https://prove2.me/submissions/279defc2-2864-42a7-ae45-4d787a799d24

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9e.hex_4e.Thm_RH1E6S12_part_023_0
import Theorems.hex_f6.hex_03.Thm_RH1E6S12_part_023_1
import Theorems.hex_93.hex_46.Thm_RH1E6S12_part_023_2
import Theorems.hex_04.hex_f7.Thm_RH1E6S12_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_023 : RS5.BandZeros ((46702605153 : ℝ) / 65536) ((46738540116 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46702605153 : ℝ) / 65536) ((46738540116 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_023 <;> assumption
