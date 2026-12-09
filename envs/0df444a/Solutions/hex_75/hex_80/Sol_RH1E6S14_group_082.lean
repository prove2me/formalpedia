-- Prove2me | solution 1 for RH1E6S14.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:19:55.713852+00:00
-- url     : https://prove2.me/submissions/2a77c078-b6eb-447c-b62d-cff1e2959a87

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_91.hex_3e.Thm_RH1E6S14_part_082_0
import Theorems.hex_a1.hex_cd.Thm_RH1E6S14_part_082_1
import Theorems.hex_f4.hex_df.Thm_RH1E6S14_part_082_2
import Theorems.hex_26.hex_08.Thm_RH1E6S14_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_082 : RS5.BandZeros ((55340569421 : ℝ) / 65536) ((55376002155 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55340569421 : ℝ) / 65536) ((55376002155 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_082 <;> assumption
