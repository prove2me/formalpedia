-- Prove2me | solution 1 for RH1E6S04.part_031_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:33:04.166685+00:00
-- url     : https://prove2.me/submissions/fc3728d3-7a0a-429c-9e9e-4ff8179ec407

import Definitions.hex_92.hex_5f.Def_RH1E6S04_D031_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0250 : RS5.BandZeros ((20870921088 : ℝ) / 65536) ((20875748279 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0250.s0 RH1E6S04_0250.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0250.s0 RH1E6S04_0250.rest = RH1E6S04_0250.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0250.s0 :: RH1E6S04_0250.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0250.s0.t = ((20870921088 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0250.s0]
  have e1 : RH1E6S04_0250.sL.t = ((20875748279 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0250.sL]
  rw [e0, e1] at h
  exact h

theorem band_0251 : RS5.BandZeros ((20875748279 : ℝ) / 65536) ((20880575367 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0251.s0 RH1E6S04_0251.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0251.s0 RH1E6S04_0251.rest = RH1E6S04_0251.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0251.s0 :: RH1E6S04_0251.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0251.s0.t = ((20875748279 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0251.s0]
  have e1 : RH1E6S04_0251.sL.t = ((20880575367 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0251.sL]
  rw [e0, e1] at h
  exact h

theorem part_031_1 : RS5.BandZeros ((20870921088 : ℝ) / 65536) ((20880575367 : ℝ) / 65536) 254 := by
  have g0 := band_0250
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0251
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20870921088 : ℝ) / 65536) ((20880575367 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_031_1 <;> assumption
