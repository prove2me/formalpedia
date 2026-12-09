-- Prove2me | solution 1 for RH1E6S13.part_014_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:36:26.877599+00:00
-- url     : https://prove2.me/submissions/39175225-854a-4e96-9d38-9da60eb6d2dc

import Definitions.hex_d3.hex_59.Def_RH1E6S13_D014_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0114 : RS5.BandZeros ((49661763516 : ℝ) / 65536) ((49666241887 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0114.s0 RH1E6S13_0114.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0114.s0 RH1E6S13_0114.rest = RH1E6S13_0114.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0114.s0 :: RH1E6S13_0114.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0114.s0.t = ((49661763516 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0114.s0]
  have e1 : RH1E6S13_0114.sL.t = ((49666241887 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0114.sL]
  rw [e0, e1] at h
  exact h

theorem band_0115 : RS5.BandZeros ((49666241887 : ℝ) / 65536) ((49670702627 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0115.s0 RH1E6S13_0115.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0115.s0 RH1E6S13_0115.rest = RH1E6S13_0115.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0115.s0 :: RH1E6S13_0115.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0115.s0.t = ((49666241887 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0115.s0]
  have e1 : RH1E6S13_0115.sL.t = ((49670702627 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0115.sL]
  rw [e0, e1] at h
  exact h

theorem part_014_1 : RS5.BandZeros ((49661763516 : ℝ) / 65536) ((49670702627 : ℝ) / 65536) 254 := by
  have g0 := band_0114
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0115
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49661763516 : ℝ) / 65536) ((49670702627 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_014_1 <;> assumption
