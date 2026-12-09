-- Prove2me | solution 1 for RH1E6S16.part_019_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:05:19.610346+00:00
-- url     : https://prove2.me/submissions/f3df90f9-b476-4f3d-b986-d7ce5e9a9f6b

import Definitions.hex_f9.hex_e8.Def_RH1E6S16_D019_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0152 : RS5.BandZeros ((59651615895 : ℝ) / 65536) ((59655985028 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0152.s0 RH1E6S16_0152.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0152.s0 RH1E6S16_0152.rest = RH1E6S16_0152.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0152.s0 :: RH1E6S16_0152.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0152.s0.t = ((59651615895 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0152.s0]
  have e1 : RH1E6S16_0152.sL.t = ((59655985028 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0152.sL]
  rw [e0, e1] at h
  exact h

theorem band_0153 : RS5.BandZeros ((59655985028 : ℝ) / 65536) ((59660417146 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0153.s0 RH1E6S16_0153.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0153.s0 RH1E6S16_0153.rest = RH1E6S16_0153.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0153.s0 :: RH1E6S16_0153.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0153.s0.t = ((59655985028 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0153.s0]
  have e1 : RH1E6S16_0153.sL.t = ((59660417146 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0153.sL]
  rw [e0, e1] at h
  exact h

theorem part_019_0 : RS5.BandZeros ((59651615895 : ℝ) / 65536) ((59660417146 : ℝ) / 65536) 254 := by
  have g0 := band_0152
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0153
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59651615895 : ℝ) / 65536) ((59660417146 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_019_0 <;> assumption
