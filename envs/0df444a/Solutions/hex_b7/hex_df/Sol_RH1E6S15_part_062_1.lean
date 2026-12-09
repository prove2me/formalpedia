-- Prove2me | solution 1 for RH1E6S15.part_062_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T11:37:10.855903+00:00
-- url     : https://prove2.me/submissions/f013e34c-52c4-417f-b6b7-ef3d4052823f

import Definitions.hex_a5.hex_84.Def_RH1E6S15_D062_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0498 : RS5.BandZeros ((57906163374 : ℝ) / 65536) ((57910548984 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0498.s0 RH1E6S15_0498.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0498.s0 RH1E6S15_0498.rest = RH1E6S15_0498.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0498.s0 :: RH1E6S15_0498.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0498.s0.t = ((57906163374 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0498.s0]
  have e1 : RH1E6S15_0498.sL.t = ((57910548984 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0498.sL]
  rw [e0, e1] at h
  exact h

theorem band_0499 : RS5.BandZeros ((57910548984 : ℝ) / 65536) ((57914976402 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0499.s0 RH1E6S15_0499.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0499.s0 RH1E6S15_0499.rest = RH1E6S15_0499.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0499.s0 :: RH1E6S15_0499.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0499.s0.t = ((57910548984 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0499.s0]
  have e1 : RH1E6S15_0499.sL.t = ((57914976402 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0499.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_1 : RS5.BandZeros ((57906163374 : ℝ) / 65536) ((57914976402 : ℝ) / 65536) 254 := by
  have g0 := band_0498
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0499
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57906163374 : ℝ) / 65536) ((57914976402 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_062_1 <;> assumption
