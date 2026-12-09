-- Prove2me | solution 1 for RH1E6S06.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:18:30.721377+00:00
-- url     : https://prove2.me/submissions/8f765fc9-4764-4cbb-89df-fc02b5276c1a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_66.hex_53.Thm_RH1E6S06_part_062_0
import Theorems.hex_a3.hex_50.Thm_RH1E6S06_part_062_1
import Theorems.hex_e6.hex_2f.Thm_RH1E6S06_part_062_2
import Theorems.hex_0d.hex_43.Thm_RH1E6S06_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_062 : RS5.BandZeros ((28550228168 : ℝ) / 65536) ((28587774563 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28550228168 : ℝ) / 65536) ((28587774563 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_062 <;> assumption
