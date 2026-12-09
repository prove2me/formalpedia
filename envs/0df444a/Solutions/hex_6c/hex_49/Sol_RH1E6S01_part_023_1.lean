-- Prove2me | solution 1 for RH1E6S01.part_023_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:10:15.607816+00:00
-- url     : https://prove2.me/submissions/de5875e3-419a-4296-b45a-8a66bbb0ad61

import Definitions.hex_28.hex_88.Def_RH1E6S01_D023_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0186 : RS5.BandZeros ((10790809291 : ℝ) / 65536) ((10795949411 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0186.s0 RH1E6S01_0186.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0186.s0 RH1E6S01_0186.rest = RH1E6S01_0186.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0186.s0 :: RH1E6S01_0186.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0186.s0.t = ((10790809291 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0186.s0]
  have e1 : RH1E6S01_0186.sL.t = ((10795949411 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0186.sL]
  rw [e0, e1] at h
  exact h

theorem band_0187 : RS5.BandZeros ((10795949411 : ℝ) / 65536) ((10801099407 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0187.s0 RH1E6S01_0187.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0187.s0 RH1E6S01_0187.rest = RH1E6S01_0187.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0187.s0 :: RH1E6S01_0187.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0187.s0.t = ((10795949411 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0187.s0]
  have e1 : RH1E6S01_0187.sL.t = ((10801099407 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0187.sL]
  rw [e0, e1] at h
  exact h

theorem part_023_1 : RS5.BandZeros ((10790809291 : ℝ) / 65536) ((10801099407 : ℝ) / 65536) 254 := by
  have g0 := band_0186
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0187
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10790809291 : ℝ) / 65536) ((10801099407 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_023_1 <;> assumption
