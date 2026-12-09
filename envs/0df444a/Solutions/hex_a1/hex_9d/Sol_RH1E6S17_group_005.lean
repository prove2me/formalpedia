-- Prove2me | solution 1 for RH1E6S17.group_005
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T20:02:30.925595+00:00
-- url     : https://prove2.me/submissions/3bed8dff-190d-4038-8d66-69212657a2d0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cb.hex_04.Thm_RH1E6S17_part_005_0
import Theorems.hex_a4.hex_35.Thm_RH1E6S17_part_005_1
import Theorems.hex_9d.hex_f1.Thm_RH1E6S17_part_005_2
import Theorems.hex_50.hex_12.Thm_RH1E6S17_part_005_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_005 : RS5.BandZeros ((62434586905 : ℝ) / 65536) ((62469648106 : ℝ) / 65536) 1016 := by
  have g0 := part_005_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_005_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_005_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_005_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62434586905 : ℝ) / 65536) ((62469648106 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_005 <;> assumption
