-- Prove2me | solution 1 for RH1E6S12.group_032
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:09:11.989872+00:00
-- url     : https://prove2.me/submissions/0df592ef-a899-428b-8fdb-f7127b47b589

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0e.hex_27.Thm_RH1E6S12_part_032_0
import Theorems.hex_02.hex_1f.Thm_RH1E6S12_part_032_1
import Theorems.hex_0b.hex_40.Thm_RH1E6S12_part_032_2
import Theorems.hex_72.hex_67.Thm_RH1E6S12_part_032_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_032 : RS5.BandZeros ((47026017956 : ℝ) / 65536) ((47061941277 : ℝ) / 65536) 1016 := by
  have g0 := part_032_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_032_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_032_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_032_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47026017956 : ℝ) / 65536) ((47061941277 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_032 <;> assumption
