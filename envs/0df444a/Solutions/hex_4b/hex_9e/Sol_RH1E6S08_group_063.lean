-- Prove2me | solution 1 for RH1E6S08.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:10:57.325838+00:00
-- url     : https://prove2.me/submissions/db04380e-e7eb-406f-aedb-8ed378ed888d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_55.hex_ec.Thm_RH1E6S08_part_063_0
import Theorems.hex_da.hex_78.Thm_RH1E6S08_part_063_1
import Theorems.hex_a8.hex_01.Thm_RH1E6S08_part_063_2
import Theorems.hex_ef.hex_60.Thm_RH1E6S08_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_063 : RS5.BandZeros ((35096545159 : ℝ) / 65536) ((35133378975 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35096545159 : ℝ) / 65536) ((35133378975 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_063 <;> assumption
