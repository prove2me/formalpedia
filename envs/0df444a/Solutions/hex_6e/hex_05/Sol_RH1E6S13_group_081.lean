-- Prove2me | solution 1 for RH1E6S13.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:59:04.375097+00:00
-- url     : https://prove2.me/submissions/6ca20a65-9a4d-48cd-96f6-c117c0632c2a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_ef.Thm_RH1E6S13_part_081_0
import Theorems.hex_72.hex_d0.Thm_RH1E6S13_part_081_1
import Theorems.hex_66.hex_b9.Thm_RH1E6S13_part_081_2
import Theorems.hex_64.hex_0a.Thm_RH1E6S13_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_081 : RS5.BandZeros ((52043727227 : ℝ) / 65536) ((52079331544 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52043727227 : ℝ) / 65536) ((52079331544 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_081 <;> assumption
