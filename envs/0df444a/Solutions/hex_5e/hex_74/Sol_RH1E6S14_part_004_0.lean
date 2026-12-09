-- Prove2me | solution 1 for RH1E6S14.part_004_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:39:58.837645+00:00
-- url     : https://prove2.me/submissions/f20636d9-45c7-48db-a8e4-2230439be42b

import Definitions.hex_b4.hex_20.Def_RH1E6S14_D004_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0032 : RS5.BandZeros ((52571141307 : ℝ) / 65536) ((52575596804 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0032.s0 RH1E6S14_0032.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0032.s0 RH1E6S14_0032.rest = RH1E6S14_0032.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0032.s0 :: RH1E6S14_0032.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0032.s0.t = ((52571141307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0032.s0]
  have e1 : RH1E6S14_0032.sL.t = ((52575596804 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0032.sL]
  rw [e0, e1] at h
  exact h

theorem band_0033 : RS5.BandZeros ((52575596804 : ℝ) / 65536) ((52580048168 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0033.s0 RH1E6S14_0033.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0033.s0 RH1E6S14_0033.rest = RH1E6S14_0033.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0033.s0 :: RH1E6S14_0033.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0033.s0.t = ((52575596804 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0033.s0]
  have e1 : RH1E6S14_0033.sL.t = ((52580048168 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0033.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_0 : RS5.BandZeros ((52571141307 : ℝ) / 65536) ((52580048168 : ℝ) / 65536) 254 := by
  have g0 := band_0032
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0033
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52571141307 : ℝ) / 65536) ((52580048168 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_004_0 <;> assumption
