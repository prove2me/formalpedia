-- Prove2me | solution 1 for RH1E6S17.part_079_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:02:18.075567+00:00
-- url     : https://prove2.me/submissions/422c00f9-6ab9-44c0-a0a5-ac9255001b2b

import Definitions.hex_ab.hex_28.Def_RH1E6S17_D079_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0636 : RS5.BandZeros ((65042828810 : ℝ) / 65536) ((65047206242 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0636.s0 RH1E6S17_0636.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0636.s0 RH1E6S17_0636.rest = RH1E6S17_0636.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0636.s0 :: RH1E6S17_0636.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0636.s0.t = ((65042828810 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0636.s0]
  have e1 : RH1E6S17_0636.sL.t = ((65047206242 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0636.sL]
  rw [e0, e1] at h
  exact h

theorem band_0637 : RS5.BandZeros ((65047206242 : ℝ) / 65536) ((65051575048 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0637.s0 RH1E6S17_0637.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0637.s0 RH1E6S17_0637.rest = RH1E6S17_0637.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0637.s0 :: RH1E6S17_0637.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0637.s0.t = ((65047206242 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0637.s0]
  have e1 : RH1E6S17_0637.sL.t = ((65051575048 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0637.sL]
  rw [e0, e1] at h
  exact h

theorem part_079_2 : RS5.BandZeros ((65042828810 : ℝ) / 65536) ((65051575048 : ℝ) / 65536) 254 := by
  have g0 := band_0636
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0637
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65042828810 : ℝ) / 65536) ((65051575048 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_079_2 <;> assumption
