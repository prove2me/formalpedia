-- Prove2me | solution 1 for RH1E6S17.part_059_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:57:48.422251+00:00
-- url     : https://prove2.me/submissions/6495ff35-8abc-4416-a306-303807d59547

import Definitions.hex_c7.hex_21.Def_RH1E6S17_D059_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0478 : RS5.BandZeros ((64352270023 : ℝ) / 65536) ((64356625537 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0478.s0 RH1E6S17_0478.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0478.s0 RH1E6S17_0478.rest = RH1E6S17_0478.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0478.s0 :: RH1E6S17_0478.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0478.s0.t = ((64352270023 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0478.s0]
  have e1 : RH1E6S17_0478.sL.t = ((64356625537 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0478.sL]
  rw [e0, e1] at h
  exact h

theorem band_0479 : RS5.BandZeros ((64356625537 : ℝ) / 65536) ((64360989635 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0479.s0 RH1E6S17_0479.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0479.s0 RH1E6S17_0479.rest = RH1E6S17_0479.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0479.s0 :: RH1E6S17_0479.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0479.s0.t = ((64356625537 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0479.s0]
  have e1 : RH1E6S17_0479.sL.t = ((64360989635 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0479.sL]
  rw [e0, e1] at h
  exact h

theorem part_059_3 : RS5.BandZeros ((64352270023 : ℝ) / 65536) ((64360989635 : ℝ) / 65536) 254 := by
  have g0 := band_0478
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0479
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64352270023 : ℝ) / 65536) ((64360989635 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_059_3 <;> assumption
