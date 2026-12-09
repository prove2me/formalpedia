-- Prove2me | solution 1 for RH1E6S14.part_062_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:02:05.975795+00:00
-- url     : https://prove2.me/submissions/4b7cd3ee-9a65-456c-8379-bfb8ce05f558

import Definitions.hex_ba.hex_01.Def_RH1E6S14_D062_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0500 : RS5.BandZeros ((54649356387 : ℝ) / 65536) ((54653765694 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0500.s0 RH1E6S14_0500.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0500.s0 RH1E6S14_0500.rest = RH1E6S14_0500.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0500.s0 :: RH1E6S14_0500.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0500.s0.t = ((54649356387 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0500.s0]
  have e1 : RH1E6S14_0500.sL.t = ((54653765694 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0500.sL]
  rw [e0, e1] at h
  exact h

theorem band_0501 : RS5.BandZeros ((54653765694 : ℝ) / 65536) ((54658209314 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0501.s0 RH1E6S14_0501.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0501.s0 RH1E6S14_0501.rest = RH1E6S14_0501.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0501.s0 :: RH1E6S14_0501.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0501.s0.t = ((54653765694 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0501.s0]
  have e1 : RH1E6S14_0501.sL.t = ((54658209314 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0501.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_2 : RS5.BandZeros ((54649356387 : ℝ) / 65536) ((54658209314 : ℝ) / 65536) 254 := by
  have g0 := band_0500
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0501
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54649356387 : ℝ) / 65536) ((54658209314 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_062_2 <;> assumption
