-- Prove2me | solution 1 for RH1E6S14.part_067_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:19:39.586462+00:00
-- url     : https://prove2.me/submissions/dcfd5713-deef-40da-9ec5-ca5374ecb9b8

import Definitions.hex_f3.hex_57.Def_RH1E6S14_D067_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0536 : RS5.BandZeros ((54808901544 : ℝ) / 65536) ((54813351888 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0536.s0 RH1E6S14_0536.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0536.s0 RH1E6S14_0536.rest = RH1E6S14_0536.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0536.s0 :: RH1E6S14_0536.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0536.s0.t = ((54808901544 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0536.s0]
  have e1 : RH1E6S14_0536.sL.t = ((54813351888 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0536.sL]
  rw [e0, e1] at h
  exact h

theorem band_0537 : RS5.BandZeros ((54813351888 : ℝ) / 65536) ((54817783570 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0537.s0 RH1E6S14_0537.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0537.s0 RH1E6S14_0537.rest = RH1E6S14_0537.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0537.s0 :: RH1E6S14_0537.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0537.s0.t = ((54813351888 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0537.s0]
  have e1 : RH1E6S14_0537.sL.t = ((54817783570 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0537.sL]
  rw [e0, e1] at h
  exact h

theorem part_067_0 : RS5.BandZeros ((54808901544 : ℝ) / 65536) ((54817783570 : ℝ) / 65536) 254 := by
  have g0 := band_0536
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0537
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54808901544 : ℝ) / 65536) ((54817783570 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_067_0 <;> assumption
