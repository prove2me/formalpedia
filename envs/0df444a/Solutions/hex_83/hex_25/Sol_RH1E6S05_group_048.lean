-- Prove2me | solution 1 for RH1E6S05.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:31:51.702227+00:00
-- url     : https://prove2.me/submissions/fdaab772-c302-482f-830f-f6aa77bb54bf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e4.hex_40.Thm_RH1E6S05_part_048_0
import Theorems.hex_fe.hex_21.Thm_RH1E6S05_part_048_1
import Theorems.hex_4e.hex_43.Thm_RH1E6S05_part_048_2
import Theorems.hex_ea.hex_39.Thm_RH1E6S05_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_048 : RS5.BandZeros ((24768719485 : ℝ) / 65536) ((24806752611 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24768719485 : ℝ) / 65536) ((24806752611 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_048 <;> assumption
