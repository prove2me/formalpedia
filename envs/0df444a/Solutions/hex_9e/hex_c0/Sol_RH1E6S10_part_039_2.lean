-- Prove2me | solution 1 for RH1E6S10.part_039_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:46:17.726856+00:00
-- url     : https://prove2.me/submissions/2ffa57e0-f453-48a1-a3fb-6c12ffd0fd1c

import Definitions.hex_3e.hex_83.Def_RH1E6S10_D039_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0316 : RS5.BandZeros ((40760499366 : ℝ) / 65536) ((40765027785 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0316.s0 RH1E6S10_0316.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0316.s0 RH1E6S10_0316.rest = RH1E6S10_0316.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0316.s0 :: RH1E6S10_0316.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0316.s0.t = ((40760499366 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0316.s0]
  have e1 : RH1E6S10_0316.sL.t = ((40765027785 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0316.sL]
  rw [e0, e1] at h
  exact h

theorem band_0317 : RS5.BandZeros ((40765027785 : ℝ) / 65536) ((40769600907 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0317.s0 RH1E6S10_0317.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0317.s0 RH1E6S10_0317.rest = RH1E6S10_0317.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0317.s0 :: RH1E6S10_0317.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0317.s0.t = ((40765027785 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0317.s0]
  have e1 : RH1E6S10_0317.sL.t = ((40769600907 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0317.sL]
  rw [e0, e1] at h
  exact h

theorem part_039_2 : RS5.BandZeros ((40760499366 : ℝ) / 65536) ((40769600907 : ℝ) / 65536) 254 := by
  have g0 := band_0316
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0317
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40760499366 : ℝ) / 65536) ((40769600907 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_039_2 <;> assumption
