-- Prove2me | solution 1 for RH1E6S12.part_016_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:14:16.425464+00:00
-- url     : https://prove2.me/submissions/893324a1-ca69-42da-b12f-c25faaa2777d

import Definitions.hex_55.hex_31.Def_RH1E6S12_D016_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0134 : RS5.BandZeros ((46477881814 : ℝ) / 65536) ((46482389811 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0134.s0 RH1E6S12_0134.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0134.s0 RH1E6S12_0134.rest = RH1E6S12_0134.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0134.s0 :: RH1E6S12_0134.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0134.s0.t = ((46477881814 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0134.s0]
  have e1 : RH1E6S12_0134.sL.t = ((46482389811 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0134.sL]
  rw [e0, e1] at h
  exact h

theorem band_0135 : RS5.BandZeros ((46482389811 : ℝ) / 65536) ((46486884654 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0135.s0 RH1E6S12_0135.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0135.s0 RH1E6S12_0135.rest = RH1E6S12_0135.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0135.s0 :: RH1E6S12_0135.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0135.s0.t = ((46482389811 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0135.s0]
  have e1 : RH1E6S12_0135.sL.t = ((46486884654 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0135.sL]
  rw [e0, e1] at h
  exact h

theorem part_016_3 : RS5.BandZeros ((46477881814 : ℝ) / 65536) ((46486884654 : ℝ) / 65536) 254 := by
  have g0 := band_0134
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0135
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46477881814 : ℝ) / 65536) ((46486884654 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_016_3 <;> assumption
