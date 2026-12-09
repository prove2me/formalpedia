-- Prove2me | solution 1 for RH1E6S10.part_082_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:41:17.826616+00:00
-- url     : https://prove2.me/submissions/f0741160-86b2-485d-baf1-5f097fe78460

import Definitions.hex_e0.hex_d2.Def_RH1E6S10_D082_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0660 : RS5.BandZeros ((42321882104 : ℝ) / 65536) ((42326404694 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0660.s0 RH1E6S10_0660.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0660.s0 RH1E6S10_0660.rest = RH1E6S10_0660.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0660.s0 :: RH1E6S10_0660.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0660.s0.t = ((42321882104 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0660.s0]
  have e1 : RH1E6S10_0660.sL.t = ((42326404694 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0660.sL]
  rw [e0, e1] at h
  exact h

theorem band_0661 : RS5.BandZeros ((42326404694 : ℝ) / 65536) ((42330927243 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0661.s0 RH1E6S10_0661.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0661.s0 RH1E6S10_0661.rest = RH1E6S10_0661.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0661.s0 :: RH1E6S10_0661.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0661.s0.t = ((42326404694 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0661.s0]
  have e1 : RH1E6S10_0661.sL.t = ((42330927243 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0661.sL]
  rw [e0, e1] at h
  exact h

theorem part_082_2 : RS5.BandZeros ((42321882104 : ℝ) / 65536) ((42330927243 : ℝ) / 65536) 254 := by
  have g0 := band_0660
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0661
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42321882104 : ℝ) / 65536) ((42330927243 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_082_2 <;> assumption
