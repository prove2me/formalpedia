-- Prove2me | solution 1 for RH1E6S02.part_005_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:20:10.695064+00:00
-- url     : https://prove2.me/submissions/2d8c3a92-c2d3-42c5-98db-60a8c5b73eca

import Definitions.hex_84.hex_f9.Def_RH1E6S02_D005_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0044 : RS5.BandZeros ((13328946507 : ℝ) / 65536) ((13334000595 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0044.s0 RH1E6S02_0044.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0044.s0 RH1E6S02_0044.rest = RH1E6S02_0044.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0044.s0 :: RH1E6S02_0044.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0044.s0.t = ((13328946507 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0044.s0]
  have e1 : RH1E6S02_0044.sL.t = ((13334000595 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0044.sL]
  rw [e0, e1] at h
  exact h

theorem band_0045 : RS5.BandZeros ((13334000595 : ℝ) / 65536) ((13339023465 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0045.s0 RH1E6S02_0045.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0045.s0 RH1E6S02_0045.rest = RH1E6S02_0045.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0045.s0 :: RH1E6S02_0045.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0045.s0.t = ((13334000595 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0045.s0]
  have e1 : RH1E6S02_0045.sL.t = ((13339023465 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0045.sL]
  rw [e0, e1] at h
  exact h

theorem part_005_2 : RS5.BandZeros ((13328946507 : ℝ) / 65536) ((13339023465 : ℝ) / 65536) 254 := by
  have g0 := band_0044
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0045
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13328946507 : ℝ) / 65536) ((13339023465 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_005_2 <;> assumption
