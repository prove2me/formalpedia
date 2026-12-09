-- Prove2me | solution 1 for RH1E6S14.part_066_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:16:38.948173+00:00
-- url     : https://prove2.me/submissions/84322735-c584-424c-8dee-1880e6d865ab

import Definitions.hex_dc.hex_98.Def_RH1E6S14_D066_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0532 : RS5.BandZeros ((54791178713 : ℝ) / 65536) ((54795622719 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0532.s0 RH1E6S14_0532.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0532.s0 RH1E6S14_0532.rest = RH1E6S14_0532.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0532.s0 :: RH1E6S14_0532.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0532.s0.t = ((54791178713 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0532.s0]
  have e1 : RH1E6S14_0532.sL.t = ((54795622719 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0532.sL]
  rw [e0, e1] at h
  exact h

theorem band_0533 : RS5.BandZeros ((54795622719 : ℝ) / 65536) ((54800056412 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0533.s0 RH1E6S14_0533.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0533.s0 RH1E6S14_0533.rest = RH1E6S14_0533.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0533.s0 :: RH1E6S14_0533.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0533.s0.t = ((54795622719 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0533.s0]
  have e1 : RH1E6S14_0533.sL.t = ((54800056412 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0533.sL]
  rw [e0, e1] at h
  exact h

theorem part_066_2 : RS5.BandZeros ((54791178713 : ℝ) / 65536) ((54800056412 : ℝ) / 65536) 254 := by
  have g0 := band_0532
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0533
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54791178713 : ℝ) / 65536) ((54800056412 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_066_2 <;> assumption
