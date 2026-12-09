-- Prove2me | solution 1 for RH1E6S14.part_009_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:00:09.230234+00:00
-- url     : https://prove2.me/submissions/5126cc19-26f1-4eef-9ef5-11a6a909597d

import Definitions.hex_40.hex_9a.Def_RH1E6S14_D009_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0076 : RS5.BandZeros ((52766828904 : ℝ) / 65536) ((52771269937 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0076.s0 RH1E6S14_0076.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0076.s0 RH1E6S14_0076.rest = RH1E6S14_0076.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0076.s0 :: RH1E6S14_0076.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0076.s0.t = ((52766828904 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0076.s0]
  have e1 : RH1E6S14_0076.sL.t = ((52771269937 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0076.sL]
  rw [e0, e1] at h
  exact h

theorem band_0077 : RS5.BandZeros ((52771269937 : ℝ) / 65536) ((52775730340 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0077.s0 RH1E6S14_0077.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0077.s0 RH1E6S14_0077.rest = RH1E6S14_0077.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0077.s0 :: RH1E6S14_0077.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0077.s0.t = ((52771269937 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0077.s0]
  have e1 : RH1E6S14_0077.sL.t = ((52775730340 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0077.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_2 : RS5.BandZeros ((52766828904 : ℝ) / 65536) ((52775730340 : ℝ) / 65536) 254 := by
  have g0 := band_0076
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0077
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52766828904 : ℝ) / 65536) ((52775730340 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_009_2 <;> assumption
