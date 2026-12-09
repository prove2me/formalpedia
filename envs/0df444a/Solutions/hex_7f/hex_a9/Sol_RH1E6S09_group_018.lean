-- Prove2me | solution 1 for RH1E6S09.group_018
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:11:54.512553+00:00
-- url     : https://prove2.me/submissions/022ab135-04b5-43d5-a094-87e8386eeb90

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_00.hex_af.Thm_RH1E6S09_part_018_0
import Theorems.hex_b8.hex_85.Thm_RH1E6S09_part_018_1
import Theorems.hex_86.hex_47.Thm_RH1E6S09_part_018_2
import Theorems.hex_6b.hex_61.Thm_RH1E6S09_part_018_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_018 : RS5.BandZeros ((36705987207 : ℝ) / 65536) ((36742703954 : ℝ) / 65536) 1016 := by
  have g0 := part_018_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_018_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_018_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_018_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36705987207 : ℝ) / 65536) ((36742703954 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_018 <;> assumption
