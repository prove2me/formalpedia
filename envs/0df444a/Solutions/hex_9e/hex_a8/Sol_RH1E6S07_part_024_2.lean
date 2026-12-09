-- Prove2me | solution 1 for RH1E6S07.part_024_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:00:28.846874+00:00
-- url     : https://prove2.me/submissions/2cd2b98d-0720-473d-96e8-8fc0df64dcca

import Definitions.hex_6a.hex_42.Def_RH1E6S07_D024_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0196 : RS5.BandZeros ((30406832241 : ℝ) / 65536) ((30411486500 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0196.s0 RH1E6S07_0196.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0196.s0 RH1E6S07_0196.rest = RH1E6S07_0196.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0196.s0 :: RH1E6S07_0196.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0196.s0.t = ((30406832241 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0196.s0]
  have e1 : RH1E6S07_0196.sL.t = ((30411486500 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0196.sL]
  rw [e0, e1] at h
  exact h

theorem band_0197 : RS5.BandZeros ((30411486500 : ℝ) / 65536) ((30416139211 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0197.s0 RH1E6S07_0197.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0197.s0 RH1E6S07_0197.rest = RH1E6S07_0197.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0197.s0 :: RH1E6S07_0197.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0197.s0.t = ((30411486500 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0197.s0]
  have e1 : RH1E6S07_0197.sL.t = ((30416139211 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0197.sL]
  rw [e0, e1] at h
  exact h

theorem part_024_2 : RS5.BandZeros ((30406832241 : ℝ) / 65536) ((30416139211 : ℝ) / 65536) 254 := by
  have g0 := band_0196
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0197
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30406832241 : ℝ) / 65536) ((30416139211 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_024_2 <;> assumption
