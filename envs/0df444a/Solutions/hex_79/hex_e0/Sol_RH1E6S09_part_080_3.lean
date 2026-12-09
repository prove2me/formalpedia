-- Prove2me | solution 1 for RH1E6S09.part_080_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T15:49:32.207904+00:00
-- url     : https://prove2.me/submissions/389d1bd3-5311-4e74-a131-774d8e15e60f

import Definitions.hex_8d.hex_56.Def_RH1E6S09_D080_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0646 : RS5.BandZeros ((39003058024 : ℝ) / 65536) ((39007625307 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0646.s0 RH1E6S09_0646.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0646.s0 RH1E6S09_0646.rest = RH1E6S09_0646.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0646.s0 :: RH1E6S09_0646.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0646.s0.t = ((39003058024 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0646.s0]
  have e1 : RH1E6S09_0646.sL.t = ((39007625307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0646.sL]
  rw [e0, e1] at h
  exact h

theorem band_0647 : RS5.BandZeros ((39007625307 : ℝ) / 65536) ((39012179174 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0647.s0 RH1E6S09_0647.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0647.s0 RH1E6S09_0647.rest = RH1E6S09_0647.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0647.s0 :: RH1E6S09_0647.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0647.s0.t = ((39007625307 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0647.s0]
  have e1 : RH1E6S09_0647.sL.t = ((39012179174 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0647.sL]
  rw [e0, e1] at h
  exact h

theorem part_080_3 : RS5.BandZeros ((39003058024 : ℝ) / 65536) ((39012179174 : ℝ) / 65536) 254 := by
  have g0 := band_0646
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0647
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((39003058024 : ℝ) / 65536) ((39012179174 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_080_3 <;> assumption
