-- Prove2me | solution 1 for RH1E6S13.part_073_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:16:14.750811+00:00
-- url     : https://prove2.me/submissions/9c5d8693-3bff-460e-bff6-de6b162d0ad3

import Definitions.hex_1a.hex_20.Def_RH1E6S13_D073_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0590 : RS5.BandZeros ((51785470248 : ℝ) / 65536) ((51789906348 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0590.s0 RH1E6S13_0590.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0590.s0 RH1E6S13_0590.rest = RH1E6S13_0590.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0590.s0 :: RH1E6S13_0590.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0590.s0.t = ((51785470248 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0590.s0]
  have e1 : RH1E6S13_0590.sL.t = ((51789906348 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0590.sL]
  rw [e0, e1] at h
  exact h

theorem band_0591 : RS5.BandZeros ((51789906348 : ℝ) / 65536) ((51794377484 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0591.s0 RH1E6S13_0591.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0591.s0 RH1E6S13_0591.rest = RH1E6S13_0591.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0591.s0 :: RH1E6S13_0591.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0591.s0.t = ((51789906348 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0591.s0]
  have e1 : RH1E6S13_0591.sL.t = ((51794377484 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0591.sL]
  rw [e0, e1] at h
  exact h

theorem part_073_3 : RS5.BandZeros ((51785470248 : ℝ) / 65536) ((51794377484 : ℝ) / 65536) 254 := by
  have g0 := band_0590
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0591
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51785470248 : ℝ) / 65536) ((51794377484 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_073_3 <;> assumption
