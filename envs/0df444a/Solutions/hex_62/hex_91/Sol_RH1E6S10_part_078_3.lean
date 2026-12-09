-- Prove2me | solution 1 for RH1E6S10.part_078_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:30:02.871257+00:00
-- url     : https://prove2.me/submissions/da90cf71-f1c0-453a-8030-cf04bd452fed

import Definitions.hex_26.hex_1a.Def_RH1E6S10_D078_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0630 : RS5.BandZeros ((42185908297 : ℝ) / 65536) ((42190423225 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0630.s0 RH1E6S10_0630.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0630.s0 RH1E6S10_0630.rest = RH1E6S10_0630.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0630.s0 :: RH1E6S10_0630.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0630.s0.t = ((42185908297 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0630.s0]
  have e1 : RH1E6S10_0630.sL.t = ((42190423225 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0630.sL]
  rw [e0, e1] at h
  exact h

theorem band_0631 : RS5.BandZeros ((42190423225 : ℝ) / 65536) ((42194973803 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0631.s0 RH1E6S10_0631.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0631.s0 RH1E6S10_0631.rest = RH1E6S10_0631.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0631.s0 :: RH1E6S10_0631.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0631.s0.t = ((42190423225 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0631.s0]
  have e1 : RH1E6S10_0631.sL.t = ((42194973803 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0631.sL]
  rw [e0, e1] at h
  exact h

theorem part_078_3 : RS5.BandZeros ((42185908297 : ℝ) / 65536) ((42194973803 : ℝ) / 65536) 254 := by
  have g0 := band_0630
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0631
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42185908297 : ℝ) / 65536) ((42194973803 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_078_3 <;> assumption
