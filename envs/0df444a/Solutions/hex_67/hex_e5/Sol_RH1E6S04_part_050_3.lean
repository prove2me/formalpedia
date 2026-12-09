-- Prove2me | solution 1 for RH1E6S04.part_050_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:17:53.329418+00:00
-- url     : https://prove2.me/submissions/277081a1-d2d4-41f2-975b-aedbc8eb0542

import Definitions.hex_35.hex_d9.Def_RH1E6S04_D050_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0406 : RS5.BandZeros ((21622735725 : ℝ) / 65536) ((21627556673 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0406.s0 RH1E6S04_0406.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0406.s0 RH1E6S04_0406.rest = RH1E6S04_0406.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0406.s0 :: RH1E6S04_0406.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0406.s0.t = ((21622735725 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0406.s0]
  have e1 : RH1E6S04_0406.sL.t = ((21627556673 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0406.sL]
  rw [e0, e1] at h
  exact h

theorem band_0407 : RS5.BandZeros ((21627556673 : ℝ) / 65536) ((21632368050 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0407.s0 RH1E6S04_0407.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0407.s0 RH1E6S04_0407.rest = RH1E6S04_0407.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0407.s0 :: RH1E6S04_0407.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0407.s0.t = ((21627556673 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0407.s0]
  have e1 : RH1E6S04_0407.sL.t = ((21632368050 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0407.sL]
  rw [e0, e1] at h
  exact h

theorem part_050_3 : RS5.BandZeros ((21622735725 : ℝ) / 65536) ((21632368050 : ℝ) / 65536) 254 := by
  have g0 := band_0406
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0407
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21622735725 : ℝ) / 65536) ((21632368050 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_050_3 <;> assumption
