-- Prove2me | solution 1 for RH1E6S13.group_090
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:33:49.669208+00:00
-- url     : https://prove2.me/submissions/d3628197-7119-4fd5-b679-10cce4a4aafd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_00.hex_f8.Thm_RH1E6S13_part_090_0
import Theorems.hex_0e.hex_ce.Thm_RH1E6S13_part_090_1
import Theorems.hex_18.hex_21.Thm_RH1E6S13_part_090_2
import Theorems.hex_2c.hex_07.Thm_RH1E6S13_part_090_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_090 : RS5.BandZeros ((52364170465 : ℝ) / 65536) ((52399756193 : ℝ) / 65536) 1016 := by
  have g0 := part_090_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_090_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_090_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_090_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52364170465 : ℝ) / 65536) ((52399756193 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_090 <;> assumption
