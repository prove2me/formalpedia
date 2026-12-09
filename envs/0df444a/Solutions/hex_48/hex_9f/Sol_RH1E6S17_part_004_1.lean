-- Prove2me | solution 1 for RH1E6S17.part_004_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:46:58.673805+00:00
-- url     : https://prove2.me/submissions/941e5866-647f-4df5-8fa3-1682e712e3c6

import Definitions.hex_2b.hex_92.Def_RH1E6S17_D004_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0034 : RS5.BandZeros ((62408266189 : ℝ) / 65536) ((62412667423 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0034.s0 RH1E6S17_0034.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0034.s0 RH1E6S17_0034.rest = RH1E6S17_0034.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0034.s0 :: RH1E6S17_0034.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0034.s0.t = ((62408266189 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0034.s0]
  have e1 : RH1E6S17_0034.sL.t = ((62412667423 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0034.sL]
  rw [e0, e1] at h
  exact h

theorem band_0035 : RS5.BandZeros ((62412667423 : ℝ) / 65536) ((62417051371 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0035.s0 RH1E6S17_0035.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0035.s0 RH1E6S17_0035.rest = RH1E6S17_0035.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0035.s0 :: RH1E6S17_0035.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0035.s0.t = ((62412667423 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0035.s0]
  have e1 : RH1E6S17_0035.sL.t = ((62417051371 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0035.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_1 : RS5.BandZeros ((62408266189 : ℝ) / 65536) ((62417051371 : ℝ) / 65536) 254 := by
  have g0 := band_0034
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0035
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62408266189 : ℝ) / 65536) ((62417051371 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_004_1 <;> assumption
