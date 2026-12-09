-- Prove2me | solution 1 for RH1E6S11.part_059_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:50:21.907945+00:00
-- url     : https://prove2.me/submissions/f5f45aab-085f-4266-9490-c38c1b24d58f

import Definitions.hex_c0.hex_56.Def_RH1E6S11_D059_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0474 : RS5.BandZeros ((44740543024 : ℝ) / 65536) ((44745061695 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0474.s0 RH1E6S11_0474.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0474.s0 RH1E6S11_0474.rest = RH1E6S11_0474.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0474.s0 :: RH1E6S11_0474.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0474.s0.t = ((44740543024 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0474.s0]
  have e1 : RH1E6S11_0474.sL.t = ((44745061695 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0474.sL]
  rw [e0, e1] at h
  exact h

theorem band_0475 : RS5.BandZeros ((44745061695 : ℝ) / 65536) ((44749562571 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0475.s0 RH1E6S11_0475.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0475.s0 RH1E6S11_0475.rest = RH1E6S11_0475.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0475.s0 :: RH1E6S11_0475.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0475.s0.t = ((44745061695 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0475.s0]
  have e1 : RH1E6S11_0475.sL.t = ((44749562571 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0475.sL]
  rw [e0, e1] at h
  exact h

theorem part_059_1 : RS5.BandZeros ((44740543024 : ℝ) / 65536) ((44749562571 : ℝ) / 65536) 254 := by
  have g0 := band_0474
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0475
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44740543024 : ℝ) / 65536) ((44749562571 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_059_1 <;> assumption
