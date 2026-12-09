-- Prove2me | solution 1 for RH1E6S04.part_079_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:53:05.993759+00:00
-- url     : https://prove2.me/submissions/c61d5aa5-6189-4eff-b455-c3d5590e4a6f

import Definitions.hex_de.hex_d0.Def_RH1E6S04_D079_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0636 : RS5.BandZeros ((22726835986 : ℝ) / 65536) ((22731616090 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0636.s0 RH1E6S04_0636.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0636.s0 RH1E6S04_0636.rest = RH1E6S04_0636.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0636.s0 :: RH1E6S04_0636.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0636.s0.t = ((22726835986 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0636.s0]
  have e1 : RH1E6S04_0636.sL.t = ((22731616090 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0636.sL]
  rw [e0, e1] at h
  exact h

theorem band_0637 : RS5.BandZeros ((22731616090 : ℝ) / 65536) ((22736414959 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0637.s0 RH1E6S04_0637.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0637.s0 RH1E6S04_0637.rest = RH1E6S04_0637.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0637.s0 :: RH1E6S04_0637.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0637.s0.t = ((22731616090 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0637.s0]
  have e1 : RH1E6S04_0637.sL.t = ((22736414959 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0637.sL]
  rw [e0, e1] at h
  exact h

theorem part_079_2 : RS5.BandZeros ((22726835986 : ℝ) / 65536) ((22736414959 : ℝ) / 65536) 254 := by
  have g0 := band_0636
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0637
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22726835986 : ℝ) / 65536) ((22736414959 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_079_2 <;> assumption
