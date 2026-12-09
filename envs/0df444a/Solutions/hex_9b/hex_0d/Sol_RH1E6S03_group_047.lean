-- Prove2me | solution 1 for RH1E6S03.group_047
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:07:05.703391+00:00
-- url     : https://prove2.me/submissions/56968255-35ea-43e8-8be1-44ab92fee183

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bd.hex_df.Thm_RH1E6S03_part_047_0
import Theorems.hex_36.hex_1b.Thm_RH1E6S03_part_047_1
import Theorems.hex_fa.hex_41.Thm_RH1E6S03_part_047_2
import Theorems.hex_14.hex_b4.Thm_RH1E6S03_part_047_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_047 : RS5.BandZeros ((18231038420 : ℝ) / 65536) ((18270130977 : ℝ) / 65536) 1016 := by
  have g0 := part_047_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_047_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_047_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_047_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18231038420 : ℝ) / 65536) ((18270130977 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_047 <;> assumption
