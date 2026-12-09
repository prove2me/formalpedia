-- Prove2me | solution 1 for RH1E6S12.part_081_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:16:05.706041+00:00
-- url     : https://prove2.me/submissions/91432729-78c8-442c-82ab-d4fa09d400b6

import Definitions.hex_0d.hex_e3.Def_RH1E6S12_D081_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0652 : RS5.BandZeros ((48801424599 : ℝ) / 65536) ((48805881730 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0652.s0 RH1E6S12_0652.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0652.s0 RH1E6S12_0652.rest = RH1E6S12_0652.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0652.s0 :: RH1E6S12_0652.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0652.s0.t = ((48801424599 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0652.s0]
  have e1 : RH1E6S12_0652.sL.t = ((48805881730 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0652.sL]
  rw [e0, e1] at h
  exact h

theorem band_0653 : RS5.BandZeros ((48805881730 : ℝ) / 65536) ((48810374392 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0653.s0 RH1E6S12_0653.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0653.s0 RH1E6S12_0653.rest = RH1E6S12_0653.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0653.s0 :: RH1E6S12_0653.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0653.s0.t = ((48805881730 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0653.s0]
  have e1 : RH1E6S12_0653.sL.t = ((48810374392 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0653.sL]
  rw [e0, e1] at h
  exact h

theorem part_081_2 : RS5.BandZeros ((48801424599 : ℝ) / 65536) ((48810374392 : ℝ) / 65536) 254 := by
  have g0 := band_0652
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0653
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48801424599 : ℝ) / 65536) ((48810374392 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_081_2 <;> assumption
