-- Prove2me | solution 1 for RH1E6S11.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:26:17.206112+00:00
-- url     : https://prove2.me/submissions/28ff49d8-c60f-4575-8c56-259fd91a4937

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f9.hex_02.Thm_RH1E6S11_part_004_0
import Theorems.hex_65.hex_37.Thm_RH1E6S11_part_004_1
import Theorems.hex_2a.hex_f8.Thm_RH1E6S11_part_004_2
import Theorems.hex_bb.hex_16.Thm_RH1E6S11_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_004 : RS5.BandZeros ((42743293881 : ℝ) / 65536) ((42779522617 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42743293881 : ℝ) / 65536) ((42779522617 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_004 <;> assumption
