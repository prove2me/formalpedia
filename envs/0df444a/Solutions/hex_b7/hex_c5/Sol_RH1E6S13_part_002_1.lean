-- Prove2me | solution 1 for RH1E6S13.part_002_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:51:37.619012+00:00
-- url     : https://prove2.me/submissions/903ed2e7-4bb9-4243-bb8b-37a76b8a7de7

import Definitions.hex_76.hex_fe.Def_RH1E6S13_D002_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0018 : RS5.BandZeros ((49232523892 : ℝ) / 65536) ((49236987978 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0018.s0 RH1E6S13_0018.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0018.s0 RH1E6S13_0018.rest = RH1E6S13_0018.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0018.s0 :: RH1E6S13_0018.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0018.s0.t = ((49232523892 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0018.s0]
  have e1 : RH1E6S13_0018.sL.t = ((49236987978 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0018.sL]
  rw [e0, e1] at h
  exact h

theorem band_0019 : RS5.BandZeros ((49236987978 : ℝ) / 65536) ((49241460835 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0019.s0 RH1E6S13_0019.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0019.s0 RH1E6S13_0019.rest = RH1E6S13_0019.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0019.s0 :: RH1E6S13_0019.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0019.s0.t = ((49236987978 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0019.s0]
  have e1 : RH1E6S13_0019.sL.t = ((49241460835 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0019.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_1 : RS5.BandZeros ((49232523892 : ℝ) / 65536) ((49241460835 : ℝ) / 65536) 254 := by
  have g0 := band_0018
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0019
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49232523892 : ℝ) / 65536) ((49241460835 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_002_1 <;> assumption
