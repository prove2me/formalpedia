-- Prove2me | solution 1 for RH1E6S07.group_018
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:54:45.844804+00:00
-- url     : https://prove2.me/submissions/66da15b0-195d-45c2-91a0-004b82e0bcbd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e8.hex_5d.Thm_RH1E6S07_part_018_0
import Theorems.hex_f6.hex_91.Thm_RH1E6S07_part_018_1
import Theorems.hex_1d.hex_fa.Thm_RH1E6S07_part_018_2
import Theorems.hex_35.hex_ed.Thm_RH1E6S07_part_018_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_018 : RS5.BandZeros ((30164122779 : ℝ) / 65536) ((30201481163 : ℝ) / 65536) 1016 := by
  have g0 := part_018_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_018_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_018_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_018_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30164122779 : ℝ) / 65536) ((30201481163 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_018 <;> assumption
