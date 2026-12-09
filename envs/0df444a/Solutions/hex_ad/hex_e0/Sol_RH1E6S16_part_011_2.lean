-- Prove2me | solution 1 for RH1E6S16.part_011_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:38:25.880476+00:00
-- url     : https://prove2.me/submissions/dbc39ce6-7874-4307-9ce6-5a6bceb2602d

import Definitions.hex_62.hex_25.Def_RH1E6S16_D011_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0092 : RS5.BandZeros ((59387513230 : ℝ) / 65536) ((59391925207 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0092.s0 RH1E6S16_0092.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0092.s0 RH1E6S16_0092.rest = RH1E6S16_0092.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0092.s0 :: RH1E6S16_0092.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0092.s0.t = ((59387513230 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0092.s0]
  have e1 : RH1E6S16_0092.sL.t = ((59391925207 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0092.sL]
  rw [e0, e1] at h
  exact h

theorem band_0093 : RS5.BandZeros ((59391925207 : ℝ) / 65536) ((59396312067 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0093.s0 RH1E6S16_0093.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0093.s0 RH1E6S16_0093.rest = RH1E6S16_0093.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0093.s0 :: RH1E6S16_0093.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0093.s0.t = ((59391925207 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0093.s0]
  have e1 : RH1E6S16_0093.sL.t = ((59396312067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0093.sL]
  rw [e0, e1] at h
  exact h

theorem part_011_2 : RS5.BandZeros ((59387513230 : ℝ) / 65536) ((59396312067 : ℝ) / 65536) 254 := by
  have g0 := band_0092
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0093
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59387513230 : ℝ) / 65536) ((59396312067 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_011_2 <;> assumption
