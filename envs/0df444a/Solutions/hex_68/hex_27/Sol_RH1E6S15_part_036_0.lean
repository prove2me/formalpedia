-- Prove2me | solution 1 for RH1E6S15.part_036_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:59:56.521433+00:00
-- url     : https://prove2.me/submissions/e6565767-3f47-41e2-8e16-12c09363b8d2

import Definitions.hex_53.hex_6d.Def_RH1E6S15_D036_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0288 : RS5.BandZeros ((56979059010 : ℝ) / 65536) ((56983495026 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0288.s0 RH1E6S15_0288.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0288.s0 RH1E6S15_0288.rest = RH1E6S15_0288.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0288.s0 :: RH1E6S15_0288.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0288.s0.t = ((56979059010 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0288.s0]
  have e1 : RH1E6S15_0288.sL.t = ((56983495026 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0288.sL]
  rw [e0, e1] at h
  exact h

theorem band_0289 : RS5.BandZeros ((56983495026 : ℝ) / 65536) ((56987903719 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0289.s0 RH1E6S15_0289.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0289.s0 RH1E6S15_0289.rest = RH1E6S15_0289.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0289.s0 :: RH1E6S15_0289.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0289.s0.t = ((56983495026 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0289.s0]
  have e1 : RH1E6S15_0289.sL.t = ((56987903719 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0289.sL]
  rw [e0, e1] at h
  exact h

theorem part_036_0 : RS5.BandZeros ((56979059010 : ℝ) / 65536) ((56987903719 : ℝ) / 65536) 254 := by
  have g0 := band_0288
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0289
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56979059010 : ℝ) / 65536) ((56987903719 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_036_0 <;> assumption
