-- Prove2me | solution 1 for RH1E6S15.part_087_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:29:50.531832+00:00
-- url     : https://prove2.me/submissions/184958db-8f5a-4082-b1f0-7621cfcce962

import Definitions.hex_d3.hex_b1.Def_RH1E6S15_D087_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0702 : RS5.BandZeros ((58805555401 : ℝ) / 65536) ((58809948076 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0702.s0 RH1E6S15_0702.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0702.s0 RH1E6S15_0702.rest = RH1E6S15_0702.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0702.s0 :: RH1E6S15_0702.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0702.s0.t = ((58805555401 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0702.s0]
  have e1 : RH1E6S15_0702.sL.t = ((58809948076 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0702.sL]
  rw [e0, e1] at h
  exact h

theorem band_0703 : RS5.BandZeros ((58809948076 : ℝ) / 65536) ((58814380003 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0703.s0 RH1E6S15_0703.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0703.s0 RH1E6S15_0703.rest = RH1E6S15_0703.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0703.s0 :: RH1E6S15_0703.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0703.s0.t = ((58809948076 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0703.s0]
  have e1 : RH1E6S15_0703.sL.t = ((58814380003 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0703.sL]
  rw [e0, e1] at h
  exact h

theorem part_087_3 : RS5.BandZeros ((58805555401 : ℝ) / 65536) ((58814380003 : ℝ) / 65536) 254 := by
  have g0 := band_0702
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0703
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58805555401 : ℝ) / 65536) ((58814380003 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_087_3 <;> assumption
