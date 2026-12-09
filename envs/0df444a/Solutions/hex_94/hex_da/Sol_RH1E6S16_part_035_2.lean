-- Prove2me | solution 1 for RH1E6S16.part_035_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:09:21.346799+00:00
-- url     : https://prove2.me/submissions/6a2de1f6-228e-4657-bdb0-fe4e2d26b7cf

import Definitions.hex_bf.hex_63.Def_RH1E6S16_D035_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0284 : RS5.BandZeros ((60232259115 : ℝ) / 65536) ((60236661614 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0284.s0 RH1E6S16_0284.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0284.s0 RH1E6S16_0284.rest = RH1E6S16_0284.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0284.s0 :: RH1E6S16_0284.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0284.s0.t = ((60232259115 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0284.s0]
  have e1 : RH1E6S16_0284.sL.t = ((60236661614 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0284.sL]
  rw [e0, e1] at h
  exact h

theorem band_0285 : RS5.BandZeros ((60236661614 : ℝ) / 65536) ((60241041835 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0285.s0 RH1E6S16_0285.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0285.s0 RH1E6S16_0285.rest = RH1E6S16_0285.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0285.s0 :: RH1E6S16_0285.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0285.s0.t = ((60236661614 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0285.s0]
  have e1 : RH1E6S16_0285.sL.t = ((60241041835 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0285.sL]
  rw [e0, e1] at h
  exact h

theorem part_035_2 : RS5.BandZeros ((60232259115 : ℝ) / 65536) ((60241041835 : ℝ) / 65536) 254 := by
  have g0 := band_0284
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0285
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60232259115 : ℝ) / 65536) ((60241041835 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_035_2 <;> assumption
