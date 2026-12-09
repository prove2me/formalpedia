-- Prove2me | solution 1 for RH1E6S10.part_044_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:54:57.202625+00:00
-- url     : https://prove2.me/submissions/faf90045-49f8-46e6-8de3-83d18a25dc34

import Definitions.hex_5e.hex_53.Def_RH1E6S10_D044_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0356 : RS5.BandZeros ((40942299884 : ℝ) / 65536) ((40946862336 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0356.s0 RH1E6S10_0356.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0356.s0 RH1E6S10_0356.rest = RH1E6S10_0356.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0356.s0 :: RH1E6S10_0356.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0356.s0.t = ((40942299884 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0356.s0]
  have e1 : RH1E6S10_0356.sL.t = ((40946862336 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0356.sL]
  rw [e0, e1] at h
  exact h

theorem band_0357 : RS5.BandZeros ((40946862336 : ℝ) / 65536) ((40951424744 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0357.s0 RH1E6S10_0357.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0357.s0 RH1E6S10_0357.rest = RH1E6S10_0357.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0357.s0 :: RH1E6S10_0357.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0357.s0.t = ((40946862336 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0357.s0]
  have e1 : RH1E6S10_0357.sL.t = ((40951424744 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0357.sL]
  rw [e0, e1] at h
  exact h

theorem part_044_2 : RS5.BandZeros ((40942299884 : ℝ) / 65536) ((40951424744 : ℝ) / 65536) 254 := by
  have g0 := band_0356
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0357
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40942299884 : ℝ) / 65536) ((40951424744 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_044_2 <;> assumption
