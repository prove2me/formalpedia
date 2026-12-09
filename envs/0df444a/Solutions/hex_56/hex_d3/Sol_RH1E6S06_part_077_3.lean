-- Prove2me | solution 1 for RH1E6S06.part_077_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:22:25.125217+00:00
-- url     : https://prove2.me/submissions/c7759ccb-c47f-4e2d-a066-32df75a79822

import Definitions.hex_0e.hex_55.Def_RH1E6S06_D077_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0622 : RS5.BandZeros ((29140835818 : ℝ) / 65536) ((29145519734 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0622.s0 RH1E6S06_0622.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0622.s0 RH1E6S06_0622.rest = RH1E6S06_0622.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0622.s0 :: RH1E6S06_0622.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0622.s0.t = ((29140835818 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0622.s0]
  have e1 : RH1E6S06_0622.sL.t = ((29145519734 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0622.sL]
  rw [e0, e1] at h
  exact h

theorem band_0623 : RS5.BandZeros ((29145519734 : ℝ) / 65536) ((29150184414 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0623.s0 RH1E6S06_0623.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0623.s0 RH1E6S06_0623.rest = RH1E6S06_0623.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0623.s0 :: RH1E6S06_0623.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0623.s0.t = ((29145519734 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0623.s0]
  have e1 : RH1E6S06_0623.sL.t = ((29150184414 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0623.sL]
  rw [e0, e1] at h
  exact h

theorem part_077_3 : RS5.BandZeros ((29140835818 : ℝ) / 65536) ((29150184414 : ℝ) / 65536) 254 := by
  have g0 := band_0622
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0623
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29140835818 : ℝ) / 65536) ((29150184414 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_077_3 <;> assumption
