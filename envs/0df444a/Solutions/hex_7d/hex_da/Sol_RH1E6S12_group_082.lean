-- Prove2me | solution 1 for RH1E6S12.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:24:42.490008+00:00
-- url     : https://prove2.me/submissions/4506f84e-24f8-41bd-86c9-36abaa410539

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_eb.hex_27.Thm_RH1E6S12_part_082_0
import Theorems.hex_1a.hex_18.Thm_RH1E6S12_part_082_1
import Theorems.hex_51.hex_df.Thm_RH1E6S12_part_082_2
import Theorems.hex_35.hex_29.Thm_RH1E6S12_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_082 : RS5.BandZeros ((48819318257 : ℝ) / 65536) ((48855131180 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48819318257 : ℝ) / 65536) ((48855131180 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_082 <;> assumption
