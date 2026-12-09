-- Prove2me | solution 1 for RH1E6S02.part_009_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:29:41.466639+00:00
-- url     : https://prove2.me/submissions/0c9ce582-01ed-4c59-bb41-e61d67abade9

import Definitions.hex_d1.hex_e4.Def_RH1E6S02_D009_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0078 : RS5.BandZeros ((13500060717 : ℝ) / 65536) ((13505103560 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0078.s0 RH1E6S02_0078.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0078.s0 RH1E6S02_0078.rest = RH1E6S02_0078.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0078.s0 :: RH1E6S02_0078.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0078.s0.t = ((13500060717 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0078.s0]
  have e1 : RH1E6S02_0078.sL.t = ((13505103560 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0078.sL]
  rw [e0, e1] at h
  exact h

theorem band_0079 : RS5.BandZeros ((13505103560 : ℝ) / 65536) ((13510107172 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0079.s0 RH1E6S02_0079.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0079.s0 RH1E6S02_0079.rest = RH1E6S02_0079.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0079.s0 :: RH1E6S02_0079.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0079.s0.t = ((13505103560 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0079.s0]
  have e1 : RH1E6S02_0079.sL.t = ((13510107172 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0079.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_3 : RS5.BandZeros ((13500060717 : ℝ) / 65536) ((13510107172 : ℝ) / 65536) 254 := by
  have g0 := band_0078
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0079
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13500060717 : ℝ) / 65536) ((13510107172 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_009_3 <;> assumption
