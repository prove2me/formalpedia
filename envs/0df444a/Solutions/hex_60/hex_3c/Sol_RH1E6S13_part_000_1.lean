-- Prove2me | solution 1 for RH1E6S13.part_000_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:48:30.948804+00:00
-- url     : https://prove2.me/submissions/fc072472-73c6-4c80-9791-d8aa30cf984d

import Definitions.hex_b8.hex_c8.Def_RH1E6S13_D000_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0002 : RS5.BandZeros ((49160961712 : ℝ) / 65536) ((49165426354 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0002.s0 RH1E6S13_0002.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0002.s0 RH1E6S13_0002.rest = RH1E6S13_0002.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0002.s0 :: RH1E6S13_0002.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0002.s0.t = ((49160961712 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0002.s0]
  have e1 : RH1E6S13_0002.sL.t = ((49165426354 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0002.sL]
  rw [e0, e1] at h
  exact h

theorem band_0003 : RS5.BandZeros ((49165426354 : ℝ) / 65536) ((49169899767 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0003.s0 RH1E6S13_0003.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0003.s0 RH1E6S13_0003.rest = RH1E6S13_0003.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0003.s0 :: RH1E6S13_0003.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0003.s0.t = ((49165426354 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0003.s0]
  have e1 : RH1E6S13_0003.sL.t = ((49169899767 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0003.sL]
  rw [e0, e1] at h
  exact h

theorem part_000_1 : RS5.BandZeros ((49160961712 : ℝ) / 65536) ((49169899767 : ℝ) / 65536) 254 := by
  have g0 := band_0002
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0003
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49160961712 : ℝ) / 65536) ((49169899767 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_000_1 <;> assumption
