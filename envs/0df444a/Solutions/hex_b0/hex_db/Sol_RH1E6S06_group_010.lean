-- Prove2me | solution 1 for RH1E6S06.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:48:35.501149+00:00
-- url     : https://prove2.me/submissions/71ccd5a6-637b-49e4-8ae8-b624f48d97d6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_78.hex_ae.Thm_RH1E6S06_part_010_0
import Theorems.hex_05.hex_f5.Thm_RH1E6S06_part_010_1
import Theorems.hex_a3.hex_5d.Thm_RH1E6S06_part_010_2
import Theorems.hex_6a.hex_26.Thm_RH1E6S06_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_010 : RS5.BandZeros ((26592384423 : ℝ) / 65536) ((26630149793 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26592384423 : ℝ) / 65536) ((26630149793 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_010 <;> assumption
