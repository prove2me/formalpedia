-- Prove2me | solution 1 for RH1E6S15.part_002_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:55:46.219095+00:00
-- url     : https://prove2.me/submissions/c340c3ca-ceb1-422e-9f6a-6757f109e3ee

import Definitions.hex_8a.hex_60.Def_RH1E6S15_D002_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0016 : RS5.BandZeros ((55776385593 : ℝ) / 65536) ((55780803584 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0016.s0 RH1E6S15_0016.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0016.s0 RH1E6S15_0016.rest = RH1E6S15_0016.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0016.s0 :: RH1E6S15_0016.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0016.s0.t = ((55776385593 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0016.s0]
  have e1 : RH1E6S15_0016.sL.t = ((55780803584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0016.sL]
  rw [e0, e1] at h
  exact h

theorem band_0017 : RS5.BandZeros ((55780803584 : ℝ) / 65536) ((55785233329 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0017.s0 RH1E6S15_0017.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0017.s0 RH1E6S15_0017.rest = RH1E6S15_0017.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0017.s0 :: RH1E6S15_0017.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0017.s0.t = ((55780803584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0017.s0]
  have e1 : RH1E6S15_0017.sL.t = ((55785233329 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0017.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_0 : RS5.BandZeros ((55776385593 : ℝ) / 65536) ((55785233329 : ℝ) / 65536) 254 := by
  have g0 := band_0016
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0017
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((55776385593 : ℝ) / 65536) ((55785233329 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_002_0 <;> assumption
