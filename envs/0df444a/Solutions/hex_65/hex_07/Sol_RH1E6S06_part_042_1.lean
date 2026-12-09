-- Prove2me | solution 1 for RH1E6S06.part_042_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:01:14.618558+00:00
-- url     : https://prove2.me/submissions/de9c3a3e-00e6-4ab5-914a-80e40c4d5eb3

import Definitions.hex_ec.hex_9e.Def_RH1E6S06_D042_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0338 : RS5.BandZeros ((27808079305 : ℝ) / 65536) ((27812797447 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0338.s0 RH1E6S06_0338.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0338.s0 RH1E6S06_0338.rest = RH1E6S06_0338.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0338.s0 :: RH1E6S06_0338.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0338.s0.t = ((27808079305 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0338.s0]
  have e1 : RH1E6S06_0338.sL.t = ((27812797447 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0338.sL]
  rw [e0, e1] at h
  exact h

theorem band_0339 : RS5.BandZeros ((27812797447 : ℝ) / 65536) ((27817491927 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0339.s0 RH1E6S06_0339.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0339.s0 RH1E6S06_0339.rest = RH1E6S06_0339.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0339.s0 :: RH1E6S06_0339.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0339.s0.t = ((27812797447 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0339.s0]
  have e1 : RH1E6S06_0339.sL.t = ((27817491927 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0339.sL]
  rw [e0, e1] at h
  exact h

theorem part_042_1 : RS5.BandZeros ((27808079305 : ℝ) / 65536) ((27817491927 : ℝ) / 65536) 254 := by
  have g0 := band_0338
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0339
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27808079305 : ℝ) / 65536) ((27817491927 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_042_1 <;> assumption
