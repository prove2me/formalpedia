-- Prove2me | solution 1 for RH1E6S04.part_052_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:22:54.092206+00:00
-- url     : https://prove2.me/submissions/7965974c-fbb1-462a-8e83-470beb272ed6

import Definitions.hex_f6.hex_74.Def_RH1E6S04_D052_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0422 : RS5.BandZeros ((21699707536 : ℝ) / 65536) ((21704517440 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0422.s0 RH1E6S04_0422.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0422.s0 RH1E6S04_0422.rest = RH1E6S04_0422.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0422.s0 :: RH1E6S04_0422.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0422.s0.t = ((21699707536 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0422.s0]
  have e1 : RH1E6S04_0422.sL.t = ((21704517440 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0422.sL]
  rw [e0, e1] at h
  exact h

theorem band_0423 : RS5.BandZeros ((21704517440 : ℝ) / 65536) ((21709327245 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0423.s0 RH1E6S04_0423.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0423.s0 RH1E6S04_0423.rest = RH1E6S04_0423.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0423.s0 :: RH1E6S04_0423.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0423.s0.t = ((21704517440 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0423.s0]
  have e1 : RH1E6S04_0423.sL.t = ((21709327245 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0423.sL]
  rw [e0, e1] at h
  exact h

theorem part_052_3 : RS5.BandZeros ((21699707536 : ℝ) / 65536) ((21709327245 : ℝ) / 65536) 254 := by
  have g0 := band_0422
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0423
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21699707536 : ℝ) / 65536) ((21709327245 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_052_3 <;> assumption
