-- Prove2me | solution 1 for RH1E6S03.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:27:53.184637+00:00
-- url     : https://prove2.me/submissions/69aba8b5-1135-4470-9bae-2334b991cf2a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f3.hex_33.Thm_RH1E6S03_part_029_0
import Theorems.hex_68.hex_bb.Thm_RH1E6S03_part_029_1
import Theorems.hex_c3.hex_57.Thm_RH1E6S03_part_029_2
import Theorems.hex_05.hex_a0.Thm_RH1E6S03_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_029 : RS5.BandZeros ((17525837063 : ℝ) / 65536) ((17565074118 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17525837063 : ℝ) / 65536) ((17565074118 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_029 <;> assumption
