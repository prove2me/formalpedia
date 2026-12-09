-- Prove2me | solution 1 for RH1E6S17.part_034_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:38:44.234611+00:00
-- url     : https://prove2.me/submissions/0e0a1e1e-6109-43c3-943a-86e68d4294fc

import Definitions.hex_66.hex_bc.Def_RH1E6S17_D034_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0276 : RS5.BandZeros ((63468440371 : ℝ) / 65536) ((63472826781 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0276.s0 RH1E6S17_0276.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0276.s0 RH1E6S17_0276.rest = RH1E6S17_0276.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0276.s0 :: RH1E6S17_0276.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0276.s0.t = ((63468440371 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0276.s0]
  have e1 : RH1E6S17_0276.sL.t = ((63472826781 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0276.sL]
  rw [e0, e1] at h
  exact h

theorem band_0277 : RS5.BandZeros ((63472826781 : ℝ) / 65536) ((63477213165 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0277.s0 RH1E6S17_0277.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0277.s0 RH1E6S17_0277.rest = RH1E6S17_0277.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0277.s0 :: RH1E6S17_0277.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0277.s0.t = ((63472826781 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0277.s0]
  have e1 : RH1E6S17_0277.sL.t = ((63477213165 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0277.sL]
  rw [e0, e1] at h
  exact h

theorem part_034_2 : RS5.BandZeros ((63468440371 : ℝ) / 65536) ((63477213165 : ℝ) / 65536) 254 := by
  have g0 := band_0276
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0277
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63468440371 : ℝ) / 65536) ((63477213165 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_034_2 <;> assumption
