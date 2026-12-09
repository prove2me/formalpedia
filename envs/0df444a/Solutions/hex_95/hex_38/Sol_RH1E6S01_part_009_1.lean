-- Prove2me | solution 1 for RH1E6S01.part_009_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:41:57.420144+00:00
-- url     : https://prove2.me/submissions/3643d1bd-5cb2-4d60-bbbf-6d71f13a4f23

import Definitions.hex_b7.hex_a9.Def_RH1E6S01_D009_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0074 : RS5.BandZeros ((10213546830 : ℝ) / 65536) ((10218735216 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0074.s0 RH1E6S01_0074.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0074.s0 RH1E6S01_0074.rest = RH1E6S01_0074.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0074.s0 :: RH1E6S01_0074.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0074.s0.t = ((10213546830 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0074.s0]
  have e1 : RH1E6S01_0074.sL.t = ((10218735216 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0074.sL]
  rw [e0, e1] at h
  exact h

theorem band_0075 : RS5.BandZeros ((10218735216 : ℝ) / 65536) ((10223892824 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0075.s0 RH1E6S01_0075.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0075.s0 RH1E6S01_0075.rest = RH1E6S01_0075.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0075.s0 :: RH1E6S01_0075.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0075.s0.t = ((10218735216 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0075.s0]
  have e1 : RH1E6S01_0075.sL.t = ((10223892824 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0075.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_1 : RS5.BandZeros ((10213546830 : ℝ) / 65536) ((10223892824 : ℝ) / 65536) 254 := by
  have g0 := band_0074
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0075
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10213546830 : ℝ) / 65536) ((10223892824 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_009_1 <;> assumption
