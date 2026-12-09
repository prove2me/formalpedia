-- Prove2me | solution 1 for RH1E6S00.group_013
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:21:17.609475+00:00
-- url     : https://prove2.me/submissions/2036252a-3df8-4f97-bf37-28992fe4a96f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_43.hex_a2.Thm_RH1E6S00_part_013_0
import Theorems.hex_67.hex_c9.Thm_RH1E6S00_part_013_1
import Theorems.hex_02.hex_bf.Thm_RH1E6S00_part_013_2
import Theorems.hex_66.hex_db.Thm_RH1E6S00_part_013_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_013 : RS5.BandZeros ((7113365057 : ℝ) / 65536) ((7156230070 : ℝ) / 65536) 1016 := by
  have g0 := part_013_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_013_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_013_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_013_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7113365057 : ℝ) / 65536) ((7156230070 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_013 <;> assumption
