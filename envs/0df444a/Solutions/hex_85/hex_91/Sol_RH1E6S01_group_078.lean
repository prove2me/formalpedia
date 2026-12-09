-- Prove2me | solution 1 for RH1E6S01.group_078
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:12:55.651055+00:00
-- url     : https://prove2.me/submissions/d810989c-94d0-4a36-ae5e-16860691d926

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_77.hex_bb.Thm_RH1E6S01_part_078_0
import Theorems.hex_b6.hex_f8.Thm_RH1E6S01_part_078_1
import Theorems.hex_68.hex_ce.Thm_RH1E6S01_part_078_2
import Theorems.hex_26.hex_0b.Thm_RH1E6S01_part_078_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_078 : RS5.BandZeros ((13020998513 : ℝ) / 65536) ((13061358874 : ℝ) / 65536) 1016 := by
  have g0 := part_078_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_078_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_078_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_078_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((13020998513 : ℝ) / 65536) ((13061358874 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_078 <;> assumption
