-- Prove2me | solution 1 for RH1E6S04.part_059_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:37:59.685816+00:00
-- url     : https://prove2.me/submissions/f19dcd01-a712-450d-aa9d-63c986e93b1d

import Definitions.hex_e6.hex_c5.Def_RH1E6S04_D059_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0476 : RS5.BandZeros ((21959302718 : ℝ) / 65536) ((21964107367 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0476.s0 RH1E6S04_0476.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0476.s0 RH1E6S04_0476.rest = RH1E6S04_0476.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0476.s0 :: RH1E6S04_0476.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0476.s0.t = ((21959302718 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0476.s0]
  have e1 : RH1E6S04_0476.sL.t = ((21964107367 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0476.sL]
  rw [e0, e1] at h
  exact h

theorem band_0477 : RS5.BandZeros ((21964107367 : ℝ) / 65536) ((21968902462 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0477.s0 RH1E6S04_0477.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0477.s0 RH1E6S04_0477.rest = RH1E6S04_0477.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0477.s0 :: RH1E6S04_0477.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0477.s0.t = ((21964107367 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0477.s0]
  have e1 : RH1E6S04_0477.sL.t = ((21968902462 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0477.sL]
  rw [e0, e1] at h
  exact h

theorem part_059_2 : RS5.BandZeros ((21959302718 : ℝ) / 65536) ((21968902462 : ℝ) / 65536) 254 := by
  have g0 := band_0476
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0477
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21959302718 : ℝ) / 65536) ((21968902462 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_059_2 <;> assumption
