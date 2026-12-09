-- Prove2me | solution 1 for RH1E6S17.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:50:03.661331+00:00
-- url     : https://prove2.me/submissions/635ec8cb-1ea6-4e80-9716-757f28847438

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_89.hex_f5.Thm_RH1E6S17_part_001_0
import Theorems.hex_91.hex_9b.Thm_RH1E6S17_part_001_1
import Theorems.hex_dc.hex_93.Thm_RH1E6S17_part_001_2
import Theorems.hex_aa.hex_c4.Thm_RH1E6S17_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_001 : RS5.BandZeros ((62294273795 : ℝ) / 65536) ((62329358870 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62294273795 : ℝ) / 65536) ((62329358870 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_001 <;> assumption
