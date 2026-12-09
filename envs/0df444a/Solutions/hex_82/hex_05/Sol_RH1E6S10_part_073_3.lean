-- Prove2me | solution 1 for RH1E6S10.part_073_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:15:53.815713+00:00
-- url     : https://prove2.me/submissions/171a4b77-3f52-405a-85cc-40586e27d84b

import Definitions.hex_fa.hex_8b.Def_RH1E6S10_D073_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0590 : RS5.BandZeros ((42004553726 : ℝ) / 65536) ((42009097119 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0590.s0 RH1E6S10_0590.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0590.s0 RH1E6S10_0590.rest = RH1E6S10_0590.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0590.s0 :: RH1E6S10_0590.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0590.s0.t = ((42004553726 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0590.s0]
  have e1 : RH1E6S10_0590.sL.t = ((42009097119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0590.sL]
  rw [e0, e1] at h
  exact h

theorem band_0591 : RS5.BandZeros ((42009097119 : ℝ) / 65536) ((42013640470 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0591.s0 RH1E6S10_0591.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0591.s0 RH1E6S10_0591.rest = RH1E6S10_0591.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0591.s0 :: RH1E6S10_0591.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0591.s0.t = ((42009097119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0591.s0]
  have e1 : RH1E6S10_0591.sL.t = ((42013640470 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0591.sL]
  rw [e0, e1] at h
  exact h

theorem part_073_3 : RS5.BandZeros ((42004553726 : ℝ) / 65536) ((42013640470 : ℝ) / 65536) 254 := by
  have g0 := band_0590
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0591
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42004553726 : ℝ) / 65536) ((42013640470 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_073_3 <;> assumption
