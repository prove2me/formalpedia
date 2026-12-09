-- Prove2me | solution 1 for RH1E6S17.part_005_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:50:13.708648+00:00
-- url     : https://prove2.me/submissions/0c9d873c-a4a5-4283-a5a1-5f5b2eae5a5c

import Definitions.hex_46.hex_e1.Def_RH1E6S17_D005_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0044 : RS5.BandZeros ((62452104768 : ℝ) / 65536) ((62456497113 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0044.s0 RH1E6S17_0044.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0044.s0 RH1E6S17_0044.rest = RH1E6S17_0044.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0044.s0 :: RH1E6S17_0044.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0044.s0.t = ((62452104768 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0044.s0]
  have e1 : RH1E6S17_0044.sL.t = ((62456497113 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0044.sL]
  rw [e0, e1] at h
  exact h

theorem band_0045 : RS5.BandZeros ((62456497113 : ℝ) / 65536) ((62460889433 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0045.s0 RH1E6S17_0045.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0045.s0 RH1E6S17_0045.rest = RH1E6S17_0045.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0045.s0 :: RH1E6S17_0045.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0045.s0.t = ((62456497113 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0045.s0]
  have e1 : RH1E6S17_0045.sL.t = ((62460889433 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0045.sL]
  rw [e0, e1] at h
  exact h

theorem part_005_2 : RS5.BandZeros ((62452104768 : ℝ) / 65536) ((62460889433 : ℝ) / 65536) 254 := by
  have g0 := band_0044
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0045
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62452104768 : ℝ) / 65536) ((62460889433 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_005_2 <;> assumption
