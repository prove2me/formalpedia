-- Prove2me | solution 1 for RH1E6S11.part_086_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:07:29.845613+00:00
-- url     : https://prove2.me/submissions/afb7acf5-78f9-42fd-962e-57e4271df7e7

import Definitions.hex_11.hex_42.Def_RH1E6S11_D086_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0690 : RS5.BandZeros ((45713747511 : ℝ) / 65536) ((45718266674 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0690.s0 RH1E6S11_0690.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0690.s0 RH1E6S11_0690.rest = RH1E6S11_0690.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0690.s0 :: RH1E6S11_0690.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0690.s0.t = ((45713747511 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0690.s0]
  have e1 : RH1E6S11_0690.sL.t = ((45718266674 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0690.sL]
  rw [e0, e1] at h
  exact h

theorem band_0691 : RS5.BandZeros ((45718266674 : ℝ) / 65536) ((45722759215 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0691.s0 RH1E6S11_0691.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0691.s0 RH1E6S11_0691.rest = RH1E6S11_0691.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0691.s0 :: RH1E6S11_0691.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0691.s0.t = ((45718266674 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0691.s0]
  have e1 : RH1E6S11_0691.sL.t = ((45722759215 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0691.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_1 : RS5.BandZeros ((45713747511 : ℝ) / 65536) ((45722759215 : ℝ) / 65536) 254 := by
  have g0 := band_0690
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0691
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45713747511 : ℝ) / 65536) ((45722759215 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_086_1 <;> assumption
