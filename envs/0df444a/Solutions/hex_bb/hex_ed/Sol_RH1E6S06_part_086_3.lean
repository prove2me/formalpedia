-- Prove2me | solution 1 for RH1E6S06.part_086_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:46:41.314976+00:00
-- url     : https://prove2.me/submissions/63c640c1-29e5-4d56-a3ea-abb278117ea1

import Definitions.hex_b0.hex_e4.Def_RH1E6S06_D086_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0694 : RS5.BandZeros ((29477826719 : ℝ) / 65536) ((29482511090 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0694.s0 RH1E6S06_0694.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0694.s0 RH1E6S06_0694.rest = RH1E6S06_0694.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0694.s0 :: RH1E6S06_0694.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0694.s0.t = ((29477826719 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0694.s0]
  have e1 : RH1E6S06_0694.sL.t = ((29482511090 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0694.sL]
  rw [e0, e1] at h
  exact h

theorem band_0695 : RS5.BandZeros ((29482511090 : ℝ) / 65536) ((29487183571 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0695.s0 RH1E6S06_0695.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0695.s0 RH1E6S06_0695.rest = RH1E6S06_0695.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0695.s0 :: RH1E6S06_0695.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0695.s0.t = ((29482511090 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0695.s0]
  have e1 : RH1E6S06_0695.sL.t = ((29487183571 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0695.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_3 : RS5.BandZeros ((29477826719 : ℝ) / 65536) ((29487183571 : ℝ) / 65536) 254 := by
  have g0 := band_0694
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0695
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29477826719 : ℝ) / 65536) ((29487183571 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_086_3 <;> assumption
