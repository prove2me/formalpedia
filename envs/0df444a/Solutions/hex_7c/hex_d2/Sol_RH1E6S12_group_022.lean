-- Prove2me | solution 1 for RH1E6S12.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:43:00.553236+00:00
-- url     : https://prove2.me/submissions/3aed4349-5b22-4a2a-b7bf-bcb05ff94fd0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c0.hex_e1.Thm_RH1E6S12_part_022_0
import Theorems.hex_b1.hex_0e.Thm_RH1E6S12_part_022_1
import Theorems.hex_40.hex_9e.Thm_RH1E6S12_part_022_2
import Theorems.hex_59.hex_e8.Thm_RH1E6S12_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_022 : RS5.BandZeros ((46666649659 : ℝ) / 65536) ((46702605153 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46666649659 : ℝ) / 65536) ((46702605153 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_022 <;> assumption
