-- Prove2me | solution 1 for RH1E6S06.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:29:47.648779+00:00
-- url     : https://prove2.me/submissions/ce2acd8c-7a2f-4ff6-a80a-ad355fdf7023

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_79.Thm_RH1E6S06_part_027_0
import Theorems.hex_82.hex_2e.Thm_RH1E6S06_part_027_1
import Theorems.hex_90.hex_33.Thm_RH1E6S06_part_027_2
import Theorems.hex_d4.hex_ff.Thm_RH1E6S06_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_027 : RS5.BandZeros ((27233841567 : ℝ) / 65536) ((27271525485 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27233841567 : ℝ) / 65536) ((27271525485 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_027 <;> assumption
