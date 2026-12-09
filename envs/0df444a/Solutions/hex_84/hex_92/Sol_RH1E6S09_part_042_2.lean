-- Prove2me | solution 1 for RH1E6S09.part_042_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:07:16.306871+00:00
-- url     : https://prove2.me/submissions/fb2cb998-46ba-439d-bc34-d804b0b5f612

import Definitions.hex_6b.hex_6a.Def_RH1E6S09_D042_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0340 : RS5.BandZeros ((37604301911 : ℝ) / 65536) ((37608892071 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0340.s0 RH1E6S09_0340.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0340.s0 RH1E6S09_0340.rest = RH1E6S09_0340.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0340.s0 :: RH1E6S09_0340.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0340.s0.t = ((37604301911 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0340.s0]
  have e1 : RH1E6S09_0340.sL.t = ((37608892071 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0340.sL]
  rw [e0, e1] at h
  exact h

theorem band_0341 : RS5.BandZeros ((37608892071 : ℝ) / 65536) ((37613467665 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0341.s0 RH1E6S09_0341.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0341.s0 RH1E6S09_0341.rest = RH1E6S09_0341.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0341.s0 :: RH1E6S09_0341.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0341.s0.t = ((37608892071 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0341.s0]
  have e1 : RH1E6S09_0341.sL.t = ((37613467665 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0341.sL]
  rw [e0, e1] at h
  exact h

theorem part_042_2 : RS5.BandZeros ((37604301911 : ℝ) / 65536) ((37613467665 : ℝ) / 65536) 254 := by
  have g0 := band_0340
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0341
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37604301911 : ℝ) / 65536) ((37613467665 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_042_2 <;> assumption
