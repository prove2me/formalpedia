-- Prove2me | solution 1 for RH1E6S09.part_065_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:48:46.268648+00:00
-- url     : https://prove2.me/submissions/cb4977be-2e38-4c51-9a58-c89040f68f30

import Definitions.hex_ef.hex_17.Def_RH1E6S09_D065_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0520 : RS5.BandZeros ((38427633993 : ℝ) / 65536) ((38432196358 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0520.s0 RH1E6S09_0520.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0520.s0 RH1E6S09_0520.rest = RH1E6S09_0520.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0520.s0 :: RH1E6S09_0520.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0520.s0.t = ((38427633993 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0520.s0]
  have e1 : RH1E6S09_0520.sL.t = ((38432196358 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0520.sL]
  rw [e0, e1] at h
  exact h

theorem band_0521 : RS5.BandZeros ((38432196358 : ℝ) / 65536) ((38436797277 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0521.s0 RH1E6S09_0521.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0521.s0 RH1E6S09_0521.rest = RH1E6S09_0521.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0521.s0 :: RH1E6S09_0521.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0521.s0.t = ((38432196358 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0521.s0]
  have e1 : RH1E6S09_0521.sL.t = ((38436797277 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0521.sL]
  rw [e0, e1] at h
  exact h

theorem part_065_0 : RS5.BandZeros ((38427633993 : ℝ) / 65536) ((38436797277 : ℝ) / 65536) 254 := by
  have g0 := band_0520
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0521
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38427633993 : ℝ) / 65536) ((38436797277 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_065_0 <;> assumption
