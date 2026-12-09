-- Prove2me | solution 1 for RH1E6S17.part_085_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:21:28.832357+00:00
-- url     : https://prove2.me/submissions/d8b7f306-a37b-4257-85ac-0084df6a2496

import Definitions.hex_b1.hex_90.Def_RH1E6S17_D085_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0686 : RS5.BandZeros ((65261248974 : ℝ) / 65536) ((65265616582 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0686.s0 RH1E6S17_0686.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0686.s0 RH1E6S17_0686.rest = RH1E6S17_0686.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0686.s0 :: RH1E6S17_0686.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0686.s0.t = ((65261248974 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0686.s0]
  have e1 : RH1E6S17_0686.sL.t = ((65265616582 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0686.sL]
  rw [e0, e1] at h
  exact h

theorem band_0687 : RS5.BandZeros ((65265616582 : ℝ) / 65536) ((65269984166 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0687.s0 RH1E6S17_0687.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0687.s0 RH1E6S17_0687.rest = RH1E6S17_0687.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0687.s0 :: RH1E6S17_0687.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0687.s0.t = ((65265616582 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0687.s0]
  have e1 : RH1E6S17_0687.sL.t = ((65269984166 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0687.sL]
  rw [e0, e1] at h
  exact h

theorem part_085_3 : RS5.BandZeros ((65261248974 : ℝ) / 65536) ((65269984166 : ℝ) / 65536) 254 := by
  have g0 := band_0686
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0687
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65261248974 : ℝ) / 65536) ((65269984166 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_085_3 <;> assumption
