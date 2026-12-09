-- Prove2me | solution 1 for RH1E6S06.group_058
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T20:41:46.214516+00:00
-- url     : https://prove2.me/submissions/e77b5a36-4f47-4d5d-8589-a642ee008618

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8e.hex_c8.Thm_RH1E6S06_part_058_0
import Theorems.hex_80.hex_3c.Thm_RH1E6S06_part_058_1
import Theorems.hex_f1.hex_ea.Thm_RH1E6S06_part_058_2
import Theorems.hex_80.hex_f6.Thm_RH1E6S06_part_058_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_058 : RS5.BandZeros ((28400072249 : ℝ) / 65536) ((28437619942 : ℝ) / 65536) 1016 := by
  have g0 := part_058_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_058_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_058_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_058_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28400072249 : ℝ) / 65536) ((28437619942 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_058 <;> assumption
