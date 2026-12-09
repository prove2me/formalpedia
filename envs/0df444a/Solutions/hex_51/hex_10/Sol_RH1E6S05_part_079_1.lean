-- Prove2me | solution 1 for RH1E6S05.part_079_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:25:44.058195+00:00
-- url     : https://prove2.me/submissions/22c0320d-2607-4745-bcef-325809b5ed68

import Definitions.hex_ba.hex_a0.Def_RH1E6S05_D079_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0634 : RS5.BandZeros ((25954224345 : ℝ) / 65536) ((25958965651 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0634.s0 RH1E6S05_0634.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0634.s0 RH1E6S05_0634.rest = RH1E6S05_0634.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0634.s0 :: RH1E6S05_0634.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0634.s0.t = ((25954224345 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0634.s0]
  have e1 : RH1E6S05_0634.sL.t = ((25958965651 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0634.sL]
  rw [e0, e1] at h
  exact h

theorem band_0635 : RS5.BandZeros ((25958965651 : ℝ) / 65536) ((25963688249 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0635.s0 RH1E6S05_0635.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0635.s0 RH1E6S05_0635.rest = RH1E6S05_0635.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0635.s0 :: RH1E6S05_0635.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0635.s0.t = ((25958965651 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0635.s0]
  have e1 : RH1E6S05_0635.sL.t = ((25963688249 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0635.sL]
  rw [e0, e1] at h
  exact h

theorem part_079_1 : RS5.BandZeros ((25954224345 : ℝ) / 65536) ((25963688249 : ℝ) / 65536) 254 := by
  have g0 := band_0634
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0635
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25954224345 : ℝ) / 65536) ((25963688249 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_079_1 <;> assumption
