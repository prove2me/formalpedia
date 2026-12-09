-- Prove2me | solution 1 for RH1E6S05.part_033_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T13:46:05.438171+00:00
-- url     : https://prove2.me/submissions/3c0f564b-cdad-449a-81cb-961445eae7bd

import Definitions.hex_78.hex_ef.Def_RH1E6S05_D033_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0266 : RS5.BandZeros ((24207404032 : ℝ) / 65536) ((24212147295 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0266.s0 RH1E6S05_0266.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0266.s0 RH1E6S05_0266.rest = RH1E6S05_0266.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0266.s0 :: RH1E6S05_0266.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0266.s0.t = ((24207404032 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0266.s0]
  have e1 : RH1E6S05_0266.sL.t = ((24212147295 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0266.sL]
  rw [e0, e1] at h
  exact h

theorem band_0267 : RS5.BandZeros ((24212147295 : ℝ) / 65536) ((24216909220 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0267.s0 RH1E6S05_0267.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0267.s0 RH1E6S05_0267.rest = RH1E6S05_0267.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0267.s0 :: RH1E6S05_0267.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0267.s0.t = ((24212147295 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0267.s0]
  have e1 : RH1E6S05_0267.sL.t = ((24216909220 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0267.sL]
  rw [e0, e1] at h
  exact h

theorem part_033_1 : RS5.BandZeros ((24207404032 : ℝ) / 65536) ((24216909220 : ℝ) / 65536) 254 := by
  have g0 := band_0266
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0267
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24207404032 : ℝ) / 65536) ((24216909220 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_033_1 <;> assumption
