-- Prove2me | solution 1 for RH1E6S17.group_091
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:53:21.481222+00:00
-- url     : https://prove2.me/submissions/3e1c1550-004f-4936-ac14-886691657681

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5c.hex_6d.Thm_RH1E6S17_part_091_0
import Theorems.hex_e6.hex_15.Thm_RH1E6S17_part_091_1
import Theorems.hex_8f.hex_17.Thm_RH1E6S17_part_091_2
import Theorems.hex_ed.hex_c1.Thm_RH1E6S17_part_091_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_091 : RS5.BandZeros ((65444667512 : ℝ) / 65536) ((65479582316 : ℝ) / 65536) 1016 := by
  have g0 := part_091_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_091_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_091_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_091_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65444667512 : ℝ) / 65536) ((65479582316 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_091 <;> assumption
