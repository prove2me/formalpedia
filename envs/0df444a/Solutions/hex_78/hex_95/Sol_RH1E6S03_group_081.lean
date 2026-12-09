-- Prove2me | solution 1 for RH1E6S03.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:26:02.081176+00:00
-- url     : https://prove2.me/submissions/13c75c28-149b-4381-a15d-de64f2edc7a7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6e.hex_bb.Thm_RH1E6S03_part_081_0
import Theorems.hex_2d.hex_56.Thm_RH1E6S03_part_081_1
import Theorems.hex_9e.hex_2a.Thm_RH1E6S03_part_081_2
import Theorems.hex_df.hex_ac.Thm_RH1E6S03_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_081 : RS5.BandZeros ((19556258325 : ℝ) / 65536) ((19595086895 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19556258325 : ℝ) / 65536) ((19595086895 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_081 <;> assumption
