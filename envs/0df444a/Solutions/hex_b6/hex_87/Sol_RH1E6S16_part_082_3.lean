-- Prove2me | solution 1 for RH1E6S16.part_082_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:56:38.099877+00:00
-- url     : https://prove2.me/submissions/b57f9c8d-c002-4bdb-8ae1-8b8c30b8953d

import Definitions.hex_eb.hex_9e.Def_RH1E6S16_D082_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0662 : RS5.BandZeros ((61892441119 : ℝ) / 65536) ((61896821957 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0662.s0 RH1E6S16_0662.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0662.s0 RH1E6S16_0662.rest = RH1E6S16_0662.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0662.s0 :: RH1E6S16_0662.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0662.s0.t = ((61892441119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0662.s0]
  have e1 : RH1E6S16_0662.sL.t = ((61896821957 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0662.sL]
  rw [e0, e1] at h
  exact h

theorem band_0663 : RS5.BandZeros ((61896821957 : ℝ) / 65536) ((61901231426 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0663.s0 RH1E6S16_0663.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0663.s0 RH1E6S16_0663.rest = RH1E6S16_0663.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0663.s0 :: RH1E6S16_0663.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0663.s0.t = ((61896821957 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0663.s0]
  have e1 : RH1E6S16_0663.sL.t = ((61901231426 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0663.sL]
  rw [e0, e1] at h
  exact h

theorem part_082_3 : RS5.BandZeros ((61892441119 : ℝ) / 65536) ((61901231426 : ℝ) / 65536) 254 := by
  have g0 := band_0662
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0663
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61892441119 : ℝ) / 65536) ((61901231426 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_082_3 <;> assumption
