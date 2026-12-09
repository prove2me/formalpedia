-- Prove2me | solution 1 for RH1E6S12.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:20:48.559064+00:00
-- url     : https://prove2.me/submissions/0d877e8e-83bc-4bfd-bc12-034ae9096538

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4c.hex_3f.Thm_RH1E6S12_part_036_0
import Theorems.hex_db.hex_69.Thm_RH1E6S12_part_036_1
import Theorems.hex_a0.hex_c1.Thm_RH1E6S12_part_036_2
import Theorems.hex_8d.hex_51.Thm_RH1E6S12_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_036 : RS5.BandZeros ((47169687655 : ℝ) / 65536) ((47205598168 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47169687655 : ℝ) / 65536) ((47205598168 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_036 <;> assumption
