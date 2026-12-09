-- Prove2me | solution 1 for RH1E6S04.part_028_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:27:56.883748+00:00
-- url     : https://prove2.me/submissions/625ff463-1bfe-489c-aae8-822e24c62cb6

import Definitions.hex_24.hex_df.Def_RH1E6S04_D028_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0226 : RS5.BandZeros ((20755047025 : ℝ) / 65536) ((20759876697 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0226.s0 RH1E6S04_0226.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0226.s0 RH1E6S04_0226.rest = RH1E6S04_0226.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0226.s0 :: RH1E6S04_0226.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0226.s0.t = ((20755047025 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0226.s0]
  have e1 : RH1E6S04_0226.sL.t = ((20759876697 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0226.sL]
  rw [e0, e1] at h
  exact h

theorem band_0227 : RS5.BandZeros ((20759876697 : ℝ) / 65536) ((20764696759 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0227.s0 RH1E6S04_0227.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0227.s0 RH1E6S04_0227.rest = RH1E6S04_0227.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0227.s0 :: RH1E6S04_0227.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0227.s0.t = ((20759876697 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0227.s0]
  have e1 : RH1E6S04_0227.sL.t = ((20764696759 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0227.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_1 : RS5.BandZeros ((20755047025 : ℝ) / 65536) ((20764696759 : ℝ) / 65536) 254 := by
  have g0 := band_0226
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0227
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20755047025 : ℝ) / 65536) ((20764696759 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_028_1 <;> assumption
