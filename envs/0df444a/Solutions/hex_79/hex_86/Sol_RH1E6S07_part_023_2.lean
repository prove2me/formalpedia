-- Prove2me | solution 1 for RH1E6S07.part_023_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:00:20.863407+00:00
-- url     : https://prove2.me/submissions/3b77f44b-ae5a-46de-a8f3-eb4ff35f077a

import Definitions.hex_b8.hex_79.Def_RH1E6S07_D023_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0188 : RS5.BandZeros ((30369498809 : ℝ) / 65536) ((30374169028 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0188.s0 RH1E6S07_0188.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0188.s0 RH1E6S07_0188.rest = RH1E6S07_0188.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0188.s0 :: RH1E6S07_0188.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0188.s0.t = ((30369498809 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0188.s0]
  have e1 : RH1E6S07_0188.sL.t = ((30374169028 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0188.sL]
  rw [e0, e1] at h
  exact h

theorem band_0189 : RS5.BandZeros ((30374169028 : ℝ) / 65536) ((30378832080 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0189.s0 RH1E6S07_0189.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0189.s0 RH1E6S07_0189.rest = RH1E6S07_0189.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0189.s0 :: RH1E6S07_0189.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0189.s0.t = ((30374169028 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0189.s0]
  have e1 : RH1E6S07_0189.sL.t = ((30378832080 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0189.sL]
  rw [e0, e1] at h
  exact h

theorem part_023_2 : RS5.BandZeros ((30369498809 : ℝ) / 65536) ((30378832080 : ℝ) / 65536) 254 := by
  have g0 := band_0188
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0189
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30369498809 : ℝ) / 65536) ((30378832080 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_023_2 <;> assumption
