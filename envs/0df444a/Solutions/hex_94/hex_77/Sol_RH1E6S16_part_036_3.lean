-- Prove2me | solution 1 for RH1E6S16.part_036_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:12:30.61365+00:00
-- url     : https://prove2.me/submissions/4825ed68-3596-43c6-b0e6-0fe3c5c4275f

import Definitions.hex_88.hex_bc.Def_RH1E6S16_D036_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0294 : RS5.BandZeros ((60276225747 : ℝ) / 65536) ((60280639842 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0294.s0 RH1E6S16_0294.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0294.s0 RH1E6S16_0294.rest = RH1E6S16_0294.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0294.s0 :: RH1E6S16_0294.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0294.s0.t = ((60276225747 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0294.s0]
  have e1 : RH1E6S16_0294.sL.t = ((60280639842 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0294.sL]
  rw [e0, e1] at h
  exact h

theorem band_0295 : RS5.BandZeros ((60280639842 : ℝ) / 65536) ((60285010636 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0295.s0 RH1E6S16_0295.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0295.s0 RH1E6S16_0295.rest = RH1E6S16_0295.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0295.s0 :: RH1E6S16_0295.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0295.s0.t = ((60280639842 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0295.s0]
  have e1 : RH1E6S16_0295.sL.t = ((60285010636 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0295.sL]
  rw [e0, e1] at h
  exact h

theorem part_036_3 : RS5.BandZeros ((60276225747 : ℝ) / 65536) ((60285010636 : ℝ) / 65536) 254 := by
  have g0 := band_0294
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0295
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60276225747 : ℝ) / 65536) ((60285010636 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_036_3 <;> assumption
