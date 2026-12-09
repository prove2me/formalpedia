-- Prove2me | solution 1 for RH1E6S16.part_017_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:59:17.034806+00:00
-- url     : https://prove2.me/submissions/c0a6a4cf-355b-4533-962d-c19bbec43ac8

import Definitions.hex_c9.hex_c0.Def_RH1E6S16_D017_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0136 : RS5.BandZeros ((59581196071 : ℝ) / 65536) ((59585593678 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0136.s0 RH1E6S16_0136.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0136.s0 RH1E6S16_0136.rest = RH1E6S16_0136.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0136.s0 :: RH1E6S16_0136.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0136.s0.t = ((59581196071 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0136.s0]
  have e1 : RH1E6S16_0136.sL.t = ((59585593678 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0136.sL]
  rw [e0, e1] at h
  exact h

theorem band_0137 : RS5.BandZeros ((59585593678 : ℝ) / 65536) ((59589984866 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0137.s0 RH1E6S16_0137.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0137.s0 RH1E6S16_0137.rest = RH1E6S16_0137.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0137.s0 :: RH1E6S16_0137.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0137.s0.t = ((59585593678 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0137.s0]
  have e1 : RH1E6S16_0137.sL.t = ((59589984866 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0137.sL]
  rw [e0, e1] at h
  exact h

theorem part_017_0 : RS5.BandZeros ((59581196071 : ℝ) / 65536) ((59589984866 : ℝ) / 65536) 254 := by
  have g0 := band_0136
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0137
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59581196071 : ℝ) / 65536) ((59589984866 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_017_0 <;> assumption
