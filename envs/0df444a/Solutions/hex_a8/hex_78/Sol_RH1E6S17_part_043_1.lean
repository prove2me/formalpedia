-- Prove2me | solution 1 for RH1E6S17.part_043_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:00:46.252858+00:00
-- url     : https://prove2.me/submissions/1ecd6cf5-0447-4cd3-b112-4843f2586f50

import Definitions.hex_e6.hex_b8.Def_RH1E6S17_D043_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0346 : RS5.BandZeros ((63774833519 : ℝ) / 65536) ((63779209547 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0346.s0 RH1E6S17_0346.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0346.s0 RH1E6S17_0346.rest = RH1E6S17_0346.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0346.s0 :: RH1E6S17_0346.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0346.s0.t = ((63774833519 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0346.s0]
  have e1 : RH1E6S17_0346.sL.t = ((63779209547 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0346.sL]
  rw [e0, e1] at h
  exact h

theorem band_0347 : RS5.BandZeros ((63779209547 : ℝ) / 65536) ((63783585550 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0347.s0 RH1E6S17_0347.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0347.s0 RH1E6S17_0347.rest = RH1E6S17_0347.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0347.s0 :: RH1E6S17_0347.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0347.s0.t = ((63779209547 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0347.s0]
  have e1 : RH1E6S17_0347.sL.t = ((63783585550 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0347.sL]
  rw [e0, e1] at h
  exact h

theorem part_043_1 : RS5.BandZeros ((63774833519 : ℝ) / 65536) ((63783585550 : ℝ) / 65536) 254 := by
  have g0 := band_0346
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0347
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63774833519 : ℝ) / 65536) ((63783585550 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_043_1 <;> assumption
