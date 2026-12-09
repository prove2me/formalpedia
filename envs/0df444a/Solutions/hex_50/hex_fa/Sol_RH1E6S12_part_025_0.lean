-- Prove2me | solution 1 for RH1E6S12.part_025_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:37:21.589934+00:00
-- url     : https://prove2.me/submissions/98c75362-4b73-4c6f-b190-08b33a81dbb7

import Definitions.hex_87.hex_f6.Def_RH1E6S12_D025_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0200 : RS5.BandZeros ((46774479086 : ℝ) / 65536) ((46778959592 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0200.s0 RH1E6S12_0200.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0200.s0 RH1E6S12_0200.rest = RH1E6S12_0200.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0200.s0 :: RH1E6S12_0200.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0200.s0.t = ((46774479086 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0200.s0]
  have e1 : RH1E6S12_0200.sL.t = ((46778959592 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0200.sL]
  rw [e0, e1] at h
  exact h

theorem band_0201 : RS5.BandZeros ((46778959592 : ℝ) / 65536) ((46783467581 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0201.s0 RH1E6S12_0201.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0201.s0 RH1E6S12_0201.rest = RH1E6S12_0201.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0201.s0 :: RH1E6S12_0201.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0201.s0.t = ((46778959592 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0201.s0]
  have e1 : RH1E6S12_0201.sL.t = ((46783467581 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0201.sL]
  rw [e0, e1] at h
  exact h

theorem part_025_0 : RS5.BandZeros ((46774479086 : ℝ) / 65536) ((46783467581 : ℝ) / 65536) 254 := by
  have g0 := band_0200
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0201
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46774479086 : ℝ) / 65536) ((46783467581 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_025_0 <;> assumption
