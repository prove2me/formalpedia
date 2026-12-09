-- Prove2me | solution 1 for RH1E6S13.part_074_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:16:18.710606+00:00
-- url     : https://prove2.me/submissions/14b445be-6882-46f1-b003-9833bc8c5c4a

import Definitions.hex_5a.hex_a8.Def_RH1E6S13_D074_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0594 : RS5.BandZeros ((51803275822 : ℝ) / 65536) ((51807711793 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0594.s0 RH1E6S13_0594.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0594.s0 RH1E6S13_0594.rest = RH1E6S13_0594.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0594.s0 :: RH1E6S13_0594.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0594.s0.t = ((51803275822 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0594.s0]
  have e1 : RH1E6S13_0594.sL.t = ((51807711793 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0594.sL]
  rw [e0, e1] at h
  exact h

theorem band_0595 : RS5.BandZeros ((51807711793 : ℝ) / 65536) ((51812182797 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0595.s0 RH1E6S13_0595.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0595.s0 RH1E6S13_0595.rest = RH1E6S13_0595.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0595.s0 :: RH1E6S13_0595.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0595.s0.t = ((51807711793 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0595.s0]
  have e1 : RH1E6S13_0595.sL.t = ((51812182797 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0595.sL]
  rw [e0, e1] at h
  exact h

theorem part_074_1 : RS5.BandZeros ((51803275822 : ℝ) / 65536) ((51812182797 : ℝ) / 65536) 254 := by
  have g0 := band_0594
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0595
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51803275822 : ℝ) / 65536) ((51812182797 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_074_1 <;> assumption
