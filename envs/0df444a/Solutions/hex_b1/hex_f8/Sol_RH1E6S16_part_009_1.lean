-- Prove2me | solution 1 for RH1E6S16.part_009_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:26:40.621855+00:00
-- url     : https://prove2.me/submissions/5058cedd-7e9c-44b1-a40d-709bcd28352a

import Definitions.hex_c6.hex_44.Def_RH1E6S16_D009_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0074 : RS5.BandZeros ((59308266163 : ℝ) / 65536) ((59312667092 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0074.s0 RH1E6S16_0074.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0074.s0 RH1E6S16_0074.rest = RH1E6S16_0074.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0074.s0 :: RH1E6S16_0074.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0074.s0.t = ((59308266163 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0074.s0]
  have e1 : RH1E6S16_0074.sL.t = ((59312667092 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0074.sL]
  rw [e0, e1] at h
  exact h

theorem band_0075 : RS5.BandZeros ((59312667092 : ℝ) / 65536) ((59317083477 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0075.s0 RH1E6S16_0075.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0075.s0 RH1E6S16_0075.rest = RH1E6S16_0075.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0075.s0 :: RH1E6S16_0075.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0075.s0.t = ((59312667092 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0075.s0]
  have e1 : RH1E6S16_0075.sL.t = ((59317083477 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0075.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_1 : RS5.BandZeros ((59308266163 : ℝ) / 65536) ((59317083477 : ℝ) / 65536) 254 := by
  have g0 := band_0074
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0075
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59308266163 : ℝ) / 65536) ((59317083477 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_009_1 <;> assumption
