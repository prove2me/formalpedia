-- Prove2me | solution 1 for RH1E6S06.part_027_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:21:56.190604+00:00
-- url     : https://prove2.me/submissions/77e0a105-813a-4d74-bff6-e35b8c3bf207

import Definitions.hex_5c.hex_7e.Def_RH1E6S06_D027_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0216 : RS5.BandZeros ((27233841567 : ℝ) / 65536) ((27238560498 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0216.s0 RH1E6S06_0216.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0216.s0 RH1E6S06_0216.rest = RH1E6S06_0216.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0216.s0 :: RH1E6S06_0216.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0216.s0.t = ((27233841567 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0216.s0]
  have e1 : RH1E6S06_0216.sL.t = ((27238560498 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0216.sL]
  rw [e0, e1] at h
  exact h

theorem band_0217 : RS5.BandZeros ((27238560498 : ℝ) / 65536) ((27243256033 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0217.s0 RH1E6S06_0217.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0217.s0 RH1E6S06_0217.rest = RH1E6S06_0217.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0217.s0 :: RH1E6S06_0217.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0217.s0.t = ((27238560498 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0217.s0]
  have e1 : RH1E6S06_0217.sL.t = ((27243256033 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0217.sL]
  rw [e0, e1] at h
  exact h

theorem part_027_0 : RS5.BandZeros ((27233841567 : ℝ) / 65536) ((27243256033 : ℝ) / 65536) 254 := by
  have g0 := band_0216
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0217
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27233841567 : ℝ) / 65536) ((27243256033 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_027_0 <;> assumption
