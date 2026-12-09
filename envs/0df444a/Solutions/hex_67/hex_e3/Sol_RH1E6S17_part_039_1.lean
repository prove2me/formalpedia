-- Prove2me | solution 1 for RH1E6S17.part_039_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:48:12.083847+00:00
-- url     : https://prove2.me/submissions/f0967aee-b3f6-4998-9313-5f7b6180a531

import Definitions.hex_3c.hex_22.Def_RH1E6S17_D039_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0314 : RS5.BandZeros ((63634787341 : ℝ) / 65536) ((63639155558 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0314.s0 RH1E6S17_0314.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0314.s0 RH1E6S17_0314.rest = RH1E6S17_0314.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0314.s0 :: RH1E6S17_0314.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0314.s0.t = ((63634787341 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0314.s0]
  have e1 : RH1E6S17_0314.sL.t = ((63639155558 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0314.sL]
  rw [e0, e1] at h
  exact h

theorem band_0315 : RS5.BandZeros ((63639155558 : ℝ) / 65536) ((63643558213 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0315.s0 RH1E6S17_0315.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0315.s0 RH1E6S17_0315.rest = RH1E6S17_0315.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0315.s0 :: RH1E6S17_0315.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0315.s0.t = ((63639155558 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0315.s0]
  have e1 : RH1E6S17_0315.sL.t = ((63643558213 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0315.sL]
  rw [e0, e1] at h
  exact h

theorem part_039_1 : RS5.BandZeros ((63634787341 : ℝ) / 65536) ((63643558213 : ℝ) / 65536) 254 := by
  have g0 := band_0314
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0315
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63634787341 : ℝ) / 65536) ((63643558213 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_039_1 <;> assumption
