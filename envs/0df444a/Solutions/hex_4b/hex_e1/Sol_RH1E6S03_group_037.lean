-- Prove2me | solution 1 for RH1E6S03.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:45:10.028811+00:00
-- url     : https://prove2.me/submissions/b147f955-e65e-4320-a8a1-b529d26bd038

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dd.hex_fc.Thm_RH1E6S03_part_037_0
import Theorems.hex_ac.hex_96.Thm_RH1E6S03_part_037_1
import Theorems.hex_f5.hex_73.Thm_RH1E6S03_part_037_2
import Theorems.hex_b1.hex_ae.Thm_RH1E6S03_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_037 : RS5.BandZeros ((17839562511 : ℝ) / 65536) ((17878753727 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17839562511 : ℝ) / 65536) ((17878753727 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_037 <;> assumption
