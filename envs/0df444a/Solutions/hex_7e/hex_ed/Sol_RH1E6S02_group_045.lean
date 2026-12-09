-- Prove2me | solution 1 for RH1E6S02.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:51:34.040328+00:00
-- url     : https://prove2.me/submissions/82128e39-c337-4d0c-8bec-6b184bf4dcd6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_61.hex_69.Thm_RH1E6S02_part_045_0
import Theorems.hex_11.hex_06.Thm_RH1E6S02_part_045_1
import Theorems.hex_54.hex_ec.Thm_RH1E6S02_part_045_2
import Theorems.hex_f1.hex_d8.Thm_RH1E6S02_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_045 : RS5.BandZeros ((14911511045 : ℝ) / 65536) ((14951375148 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14911511045 : ℝ) / 65536) ((14951375148 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_045 <;> assumption
