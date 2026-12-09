-- Prove2me | solution 1 for RH1E6S01.part_028_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:19:51.136869+00:00
-- url     : https://prove2.me/submissions/f63e7cd5-6b00-4765-93d1-aebd6b81958c

import Definitions.hex_6a.hex_9e.Def_RH1E6S01_D028_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0228 : RS5.BandZeros ((11006498992 : ℝ) / 65536) ((11011629134 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0228.s0 RH1E6S01_0228.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0228.s0 RH1E6S01_0228.rest = RH1E6S01_0228.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0228.s0 :: RH1E6S01_0228.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0228.s0.t = ((11006498992 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0228.s0]
  have e1 : RH1E6S01_0228.sL.t = ((11011629134 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0228.sL]
  rw [e0, e1] at h
  exact h

theorem band_0229 : RS5.BandZeros ((11011629134 : ℝ) / 65536) ((11016748944 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0229.s0 RH1E6S01_0229.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0229.s0 RH1E6S01_0229.rest = RH1E6S01_0229.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0229.s0 :: RH1E6S01_0229.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0229.s0.t = ((11011629134 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0229.s0]
  have e1 : RH1E6S01_0229.sL.t = ((11016748944 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0229.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_2 : RS5.BandZeros ((11006498992 : ℝ) / 65536) ((11016748944 : ℝ) / 65536) 254 := by
  have g0 := band_0228
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0229
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11006498992 : ℝ) / 65536) ((11016748944 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_028_2 <;> assumption
