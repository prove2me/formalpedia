-- Prove2me | solution 1 for RH1E6S05.part_063_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:43:37.165382+00:00
-- url     : https://prove2.me/submissions/7542e9f5-8190-485e-97dc-a7e336116a10

import Definitions.hex_ba.hex_75.Def_RH1E6S05_D063_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0506 : RS5.BandZeros ((25347869254 : ℝ) / 65536) ((25352620723 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0506.s0 RH1E6S05_0506.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0506.s0 RH1E6S05_0506.rest = RH1E6S05_0506.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0506.s0 :: RH1E6S05_0506.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0506.s0.t = ((25347869254 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0506.s0]
  have e1 : RH1E6S05_0506.sL.t = ((25352620723 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0506.sL]
  rw [e0, e1] at h
  exact h

theorem band_0507 : RS5.BandZeros ((25352620723 : ℝ) / 65536) ((25357381445 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0507.s0 RH1E6S05_0507.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0507.s0 RH1E6S05_0507.rest = RH1E6S05_0507.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0507.s0 :: RH1E6S05_0507.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0507.s0.t = ((25352620723 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0507.s0]
  have e1 : RH1E6S05_0507.sL.t = ((25357381445 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0507.sL]
  rw [e0, e1] at h
  exact h

theorem part_063_1 : RS5.BandZeros ((25347869254 : ℝ) / 65536) ((25357381445 : ℝ) / 65536) 254 := by
  have g0 := band_0506
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0507
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25347869254 : ℝ) / 65536) ((25357381445 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_063_1 <;> assumption
