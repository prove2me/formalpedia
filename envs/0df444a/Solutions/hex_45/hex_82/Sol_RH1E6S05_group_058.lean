-- Prove2me | solution 1 for RH1E6S05.group_058
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:41:06.777185+00:00
-- url     : https://prove2.me/submissions/eb25cdd4-1920-494d-9631-937719b254d7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f0.hex_40.Thm_RH1E6S05_part_058_0
import Theorems.hex_85.hex_6d.Thm_RH1E6S05_part_058_1
import Theorems.hex_27.hex_da.Thm_RH1E6S05_part_058_2
import Theorems.hex_0f.hex_46.Thm_RH1E6S05_part_058_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_058 : RS5.BandZeros ((25148645450 : ℝ) / 65536) ((25186598065 : ℝ) / 65536) 1016 := by
  have g0 := part_058_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_058_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_058_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_058_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25148645450 : ℝ) / 65536) ((25186598065 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_058 <;> assumption
