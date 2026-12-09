-- Prove2me | solution 1 for RH1E6S06.part_038_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:49:23.785558+00:00
-- url     : https://prove2.me/submissions/13eda790-2412-4311-a514-750df71644df

import Definitions.hex_ac.hex_5e.Def_RH1E6S06_D038_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0304 : RS5.BandZeros ((27648162460 : ℝ) / 65536) ((27652872959 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0304.s0 RH1E6S06_0304.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0304.s0 RH1E6S06_0304.rest = RH1E6S06_0304.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0304.s0 :: RH1E6S06_0304.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0304.s0.t = ((27648162460 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0304.s0]
  have e1 : RH1E6S06_0304.sL.t = ((27652872959 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0304.sL]
  rw [e0, e1] at h
  exact h

theorem band_0305 : RS5.BandZeros ((27652872959 : ℝ) / 65536) ((27657574231 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0305.s0 RH1E6S06_0305.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0305.s0 RH1E6S06_0305.rest = RH1E6S06_0305.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0305.s0 :: RH1E6S06_0305.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0305.s0.t = ((27652872959 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0305.s0]
  have e1 : RH1E6S06_0305.sL.t = ((27657574231 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0305.sL]
  rw [e0, e1] at h
  exact h

theorem part_038_0 : RS5.BandZeros ((27648162460 : ℝ) / 65536) ((27657574231 : ℝ) / 65536) 254 := by
  have g0 := band_0304
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0305
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27648162460 : ℝ) / 65536) ((27657574231 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_038_0 <;> assumption
