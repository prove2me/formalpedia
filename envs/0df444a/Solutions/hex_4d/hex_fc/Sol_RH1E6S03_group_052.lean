-- Prove2me | solution 1 for RH1E6S03.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:19:23.007085+00:00
-- url     : https://prove2.me/submissions/8963b452-f2e0-49be-8a6b-e771c15b7abc

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_73.hex_7c.Thm_RH1E6S03_part_052_0
import Theorems.hex_fb.hex_a5.Thm_RH1E6S03_part_052_1
import Theorems.hex_ba.hex_65.Thm_RH1E6S03_part_052_2
import Theorems.hex_d1.hex_0e.Thm_RH1E6S03_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_052 : RS5.BandZeros ((18426471325 : ℝ) / 65536) ((18465534617 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18426471325 : ℝ) / 65536) ((18465534617 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_052 <;> assumption
