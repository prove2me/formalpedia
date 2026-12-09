-- Prove2me | solution 1 for RH1E6S17.part_040_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:54:25.504362+00:00
-- url     : https://prove2.me/submissions/dcf8fdb3-d594-4841-818a-071f81fa90cf

import Definitions.hex_42.hex_5f.Def_RH1E6S17_D040_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0324 : RS5.BandZeros ((63678563155 : ℝ) / 65536) ((63682931121 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0324.s0 RH1E6S17_0324.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0324.s0 RH1E6S17_0324.rest = RH1E6S17_0324.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0324.s0 :: RH1E6S17_0324.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0324.s0.t = ((63678563155 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0324.s0]
  have e1 : RH1E6S17_0324.sL.t = ((63682931121 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0324.sL]
  rw [e0, e1] at h
  exact h

theorem band_0325 : RS5.BandZeros ((63682931121 : ℝ) / 65536) ((63687307677 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0325.s0 RH1E6S17_0325.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0325.s0 RH1E6S17_0325.rest = RH1E6S17_0325.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0325.s0 :: RH1E6S17_0325.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0325.s0.t = ((63682931121 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0325.s0]
  have e1 : RH1E6S17_0325.sL.t = ((63687307677 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0325.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_2 : RS5.BandZeros ((63678563155 : ℝ) / 65536) ((63687307677 : ℝ) / 65536) 254 := by
  have g0 := band_0324
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0325
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63678563155 : ℝ) / 65536) ((63687307677 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_040_2 <;> assumption
