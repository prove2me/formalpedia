-- Prove2me | solution 1 for RH1E6S16.part_020_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:11:30.183859+00:00
-- url     : https://prove2.me/submissions/ddcb94fe-c636-4a22-9d85-86189a0aa01b

import Definitions.hex_50.hex_4a.Def_RH1E6S16_D020_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0164 : RS5.BandZeros ((59704413104 : ℝ) / 65536) ((59708804754 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0164.s0 RH1E6S16_0164.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0164.s0 RH1E6S16_0164.rest = RH1E6S16_0164.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0164.s0 :: RH1E6S16_0164.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0164.s0.t = ((59704413104 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0164.s0]
  have e1 : RH1E6S16_0164.sL.t = ((59708804754 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0164.sL]
  rw [e0, e1] at h
  exact h

theorem band_0165 : RS5.BandZeros ((59708804754 : ℝ) / 65536) ((59713222362 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0165.s0 RH1E6S16_0165.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0165.s0 RH1E6S16_0165.rest = RH1E6S16_0165.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0165.s0 :: RH1E6S16_0165.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0165.s0.t = ((59708804754 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0165.s0]
  have e1 : RH1E6S16_0165.sL.t = ((59713222362 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0165.sL]
  rw [e0, e1] at h
  exact h

theorem part_020_2 : RS5.BandZeros ((59704413104 : ℝ) / 65536) ((59713222362 : ℝ) / 65536) 254 := by
  have g0 := band_0164
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0165
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59704413104 : ℝ) / 65536) ((59713222362 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_020_2 <;> assumption
