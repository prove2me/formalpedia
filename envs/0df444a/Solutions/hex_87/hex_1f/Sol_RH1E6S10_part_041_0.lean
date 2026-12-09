-- Prove2me | solution 1 for RH1E6S10.part_041_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:46:25.726816+00:00
-- url     : https://prove2.me/submissions/f74152f8-21ea-475c-92f6-6d1b16f9ced0

import Definitions.hex_4a.hex_07.Def_RH1E6S10_D041_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0328 : RS5.BandZeros ((40815052277 : ℝ) / 65536) ((40819598067 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0328.s0 RH1E6S10_0328.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0328.s0 RH1E6S10_0328.rest = RH1E6S10_0328.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0328.s0 :: RH1E6S10_0328.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0328.s0.t = ((40815052277 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0328.s0]
  have e1 : RH1E6S10_0328.sL.t = ((40819598067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0328.sL]
  rw [e0, e1] at h
  exact h

theorem band_0329 : RS5.BandZeros ((40819598067 : ℝ) / 65536) ((40824134864 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0329.s0 RH1E6S10_0329.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0329.s0 RH1E6S10_0329.rest = RH1E6S10_0329.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0329.s0 :: RH1E6S10_0329.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0329.s0.t = ((40819598067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0329.s0]
  have e1 : RH1E6S10_0329.sL.t = ((40824134864 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0329.sL]
  rw [e0, e1] at h
  exact h

theorem part_041_0 : RS5.BandZeros ((40815052277 : ℝ) / 65536) ((40824134864 : ℝ) / 65536) 254 := by
  have g0 := band_0328
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0329
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40815052277 : ℝ) / 65536) ((40824134864 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_041_0 <;> assumption
