-- Prove2me | solution 1 for RH1E6S01.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:18:04.516192+00:00
-- url     : https://prove2.me/submissions/66e24ae9-cff6-4e93-aaaf-a61b403bd78b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_05.hex_98.Thm_RH1E6S01_part_053_0
import Theorems.hex_98.hex_8f.Thm_RH1E6S01_part_053_1
import Theorems.hex_44.hex_5f.Thm_RH1E6S01_part_053_2
import Theorems.hex_08.hex_ce.Thm_RH1E6S01_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_053 : RS5.BandZeros ((12007682313 : ℝ) / 65536) ((12048380140 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12007682313 : ℝ) / 65536) ((12048380140 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_053 <;> assumption
