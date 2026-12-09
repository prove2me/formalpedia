-- Prove2me | solution 1 for RH1E6S07.part_032_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:27:10.178551+00:00
-- url     : https://prove2.me/submissions/ee3e15ec-bb3e-4955-97b4-7b77a3ba9c2a

import Definitions.hex_88.hex_35.Def_RH1E6S07_D032_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0258 : RS5.BandZeros ((30695937409 : ℝ) / 65536) ((30700589576 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0258.s0 RH1E6S07_0258.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0258.s0 RH1E6S07_0258.rest = RH1E6S07_0258.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0258.s0 :: RH1E6S07_0258.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0258.s0.t = ((30695937409 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0258.s0]
  have e1 : RH1E6S07_0258.sL.t = ((30700589576 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0258.sL]
  rw [e0, e1] at h
  exact h

theorem band_0259 : RS5.BandZeros ((30700589576 : ℝ) / 65536) ((30705254108 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0259.s0 RH1E6S07_0259.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0259.s0 RH1E6S07_0259.rest = RH1E6S07_0259.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0259.s0 :: RH1E6S07_0259.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0259.s0.t = ((30700589576 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0259.s0]
  have e1 : RH1E6S07_0259.sL.t = ((30705254108 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0259.sL]
  rw [e0, e1] at h
  exact h

theorem part_032_1 : RS5.BandZeros ((30695937409 : ℝ) / 65536) ((30705254108 : ℝ) / 65536) 254 := by
  have g0 := band_0258
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0259
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30695937409 : ℝ) / 65536) ((30705254108 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_032_1 <;> assumption
