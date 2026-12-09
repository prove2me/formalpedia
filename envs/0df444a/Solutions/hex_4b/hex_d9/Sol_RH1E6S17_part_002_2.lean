-- Prove2me | solution 1 for RH1E6S17.part_002_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:40:45.052855+00:00
-- url     : https://prove2.me/submissions/45ba6f8a-0fb5-4d40-a846-ea209f9e1cd0

import Definitions.hex_be.hex_85.Def_RH1E6S17_D002_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0020 : RS5.BandZeros ((62346896471 : ℝ) / 65536) ((62351272176 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0020.s0 RH1E6S17_0020.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0020.s0 RH1E6S17_0020.rest = RH1E6S17_0020.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0020.s0 :: RH1E6S17_0020.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0020.s0.t = ((62346896471 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0020.s0]
  have e1 : RH1E6S17_0020.sL.t = ((62351272176 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0020.sL]
  rw [e0, e1] at h
  exact h

theorem band_0021 : RS5.BandZeros ((62351272176 : ℝ) / 65536) ((62355665116 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0021.s0 RH1E6S17_0021.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0021.s0 RH1E6S17_0021.rest = RH1E6S17_0021.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0021.s0 :: RH1E6S17_0021.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0021.s0.t = ((62351272176 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0021.s0]
  have e1 : RH1E6S17_0021.sL.t = ((62355665116 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0021.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_2 : RS5.BandZeros ((62346896471 : ℝ) / 65536) ((62355665116 : ℝ) / 65536) 254 := by
  have g0 := band_0020
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0021
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62346896471 : ℝ) / 65536) ((62355665116 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_002_2 <;> assumption
