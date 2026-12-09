-- Prove2me | solution 1 for RH1E6S13.part_007_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:13:10.523209+00:00
-- url     : https://prove2.me/submissions/c48f3137-4690-48b9-94ef-c47c78732488

import Definitions.hex_08.hex_b7.Def_RH1E6S13_D007_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0058 : RS5.BandZeros ((49411421266 : ℝ) / 65536) ((49415883968 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0058.s0 RH1E6S13_0058.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0058.s0 RH1E6S13_0058.rest = RH1E6S13_0058.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0058.s0 :: RH1E6S13_0058.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0058.s0.t = ((49411421266 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0058.s0]
  have e1 : RH1E6S13_0058.sL.t = ((49415883968 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0058.sL]
  rw [e0, e1] at h
  exact h

theorem band_0059 : RS5.BandZeros ((49415883968 : ℝ) / 65536) ((49420373042 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0059.s0 RH1E6S13_0059.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0059.s0 RH1E6S13_0059.rest = RH1E6S13_0059.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0059.s0 :: RH1E6S13_0059.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0059.s0.t = ((49415883968 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0059.s0]
  have e1 : RH1E6S13_0059.sL.t = ((49420373042 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0059.sL]
  rw [e0, e1] at h
  exact h

theorem part_007_1 : RS5.BandZeros ((49411421266 : ℝ) / 65536) ((49420373042 : ℝ) / 65536) 254 := by
  have g0 := band_0058
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0059
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49411421266 : ℝ) / 65536) ((49420373042 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_007_1 <;> assumption
