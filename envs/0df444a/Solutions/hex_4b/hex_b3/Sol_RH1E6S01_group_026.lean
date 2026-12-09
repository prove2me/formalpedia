-- Prove2me | solution 1 for RH1E6S01.group_026
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:24:25.568075+00:00
-- url     : https://prove2.me/submissions/def156c4-4f84-4646-a2cf-745c92abe9be

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_46.hex_bd.Thm_RH1E6S01_part_026_0
import Theorems.hex_bb.hex_fa.Thm_RH1E6S01_part_026_1
import Theorems.hex_5a.hex_3b.Thm_RH1E6S01_part_026_2
import Theorems.hex_0a.hex_7e.Thm_RH1E6S01_part_026_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_026 : RS5.BandZeros ((10903836582 : ℝ) / 65536) ((10944898735 : ℝ) / 65536) 1016 := by
  have g0 := part_026_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_026_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_026_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_026_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10903836582 : ℝ) / 65536) ((10944898735 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_026 <;> assumption
