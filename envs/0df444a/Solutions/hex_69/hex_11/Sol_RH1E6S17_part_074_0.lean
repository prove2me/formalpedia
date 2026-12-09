-- Prove2me | solution 1 for RH1E6S17.part_074_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T23:43:12.983076+00:00
-- url     : https://prove2.me/submissions/9440fe1e-769c-42f5-afeb-f4657c9e928c

import Definitions.hex_35.hex_13.Def_RH1E6S17_D074_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0592 : RS5.BandZeros ((64850584545 : ℝ) / 65536) ((64854954457 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0592.s0 RH1E6S17_0592.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0592.s0 RH1E6S17_0592.rest = RH1E6S17_0592.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0592.s0 :: RH1E6S17_0592.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0592.s0.t = ((64850584545 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0592.s0]
  have e1 : RH1E6S17_0592.sL.t = ((64854954457 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0592.sL]
  rw [e0, e1] at h
  exact h

theorem band_0593 : RS5.BandZeros ((64854954457 : ℝ) / 65536) ((64859324344 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0593.s0 RH1E6S17_0593.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0593.s0 RH1E6S17_0593.rest = RH1E6S17_0593.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0593.s0 :: RH1E6S17_0593.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0593.s0.t = ((64854954457 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0593.s0]
  have e1 : RH1E6S17_0593.sL.t = ((64859324344 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0593.sL]
  rw [e0, e1] at h
  exact h

theorem part_074_0 : RS5.BandZeros ((64850584545 : ℝ) / 65536) ((64859324344 : ℝ) / 65536) 254 := by
  have g0 := band_0592
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0593
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64850584545 : ℝ) / 65536) ((64859324344 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_074_0 <;> assumption
