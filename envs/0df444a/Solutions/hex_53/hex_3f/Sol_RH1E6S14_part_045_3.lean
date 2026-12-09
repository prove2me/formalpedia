-- Prove2me | solution 1 for RH1E6S14.part_045_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:08:17.748796+00:00
-- url     : https://prove2.me/submissions/e86e2b31-ea29-45e5-98c0-cb6c1eb83cfb

import Definitions.hex_3f.hex_3b.Def_RH1E6S14_D045_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0366 : RS5.BandZeros ((54054997834 : ℝ) / 65536) ((54059443982 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0366.s0 RH1E6S14_0366.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0366.s0 RH1E6S14_0366.rest = RH1E6S14_0366.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0366.s0 :: RH1E6S14_0366.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0366.s0.t = ((54054997834 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0366.s0]
  have e1 : RH1E6S14_0366.sL.t = ((54059443982 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0366.sL]
  rw [e0, e1] at h
  exact h

theorem band_0367 : RS5.BandZeros ((54059443982 : ℝ) / 65536) ((54063868523 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0367.s0 RH1E6S14_0367.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0367.s0 RH1E6S14_0367.rest = RH1E6S14_0367.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0367.s0 :: RH1E6S14_0367.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0367.s0.t = ((54059443982 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0367.s0]
  have e1 : RH1E6S14_0367.sL.t = ((54063868523 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0367.sL]
  rw [e0, e1] at h
  exact h

theorem part_045_3 : RS5.BandZeros ((54054997834 : ℝ) / 65536) ((54063868523 : ℝ) / 65536) 254 := by
  have g0 := band_0366
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0367
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54054997834 : ℝ) / 65536) ((54063868523 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_045_3 <;> assumption
