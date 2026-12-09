-- Prove2me | solution 1 for RH1E6S05.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:12:31.860427+00:00
-- url     : https://prove2.me/submissions/b0038ef7-dbb3-432c-8f05-7fc66ea72843

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f7.hex_48.Thm_RH1E6S05_part_082_0
import Theorems.hex_a9.hex_c8.Thm_RH1E6S05_part_082_1
import Theorems.hex_f1.hex_fa.Thm_RH1E6S05_part_082_2
import Theorems.hex_a7.hex_73.Thm_RH1E6S05_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_082 : RS5.BandZeros ((26058310140 : ℝ) / 65536) ((26096159500 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((26058310140 : ℝ) / 65536) ((26096159500 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_082 <;> assumption
