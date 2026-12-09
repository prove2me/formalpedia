-- Prove2me | solution 1 for RH1E6S09.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:25:11.477426+00:00
-- url     : https://prove2.me/submissions/ff2a0688-9b83-4c94-aadf-7ed9305f2638

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_27.hex_08.Thm_RH1E6S09_part_001_0
import Theorems.hex_9a.hex_d6.Thm_RH1E6S09_part_001_1
import Theorems.hex_fd.hex_de.Thm_RH1E6S09_part_001_2
import Theorems.hex_ec.hex_aa.Thm_RH1E6S09_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_001 : RS5.BandZeros ((36081548255 : ℝ) / 65536) ((36118297957 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36081548255 : ℝ) / 65536) ((36118297957 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_001 <;> assumption
