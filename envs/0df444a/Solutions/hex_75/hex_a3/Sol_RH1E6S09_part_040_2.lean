-- Prove2me | solution 1 for RH1E6S09.part_040_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:01:44.383172+00:00
-- url     : https://prove2.me/submissions/79e22f9c-3a12-4af2-bdaa-0f94745727ac

import Definitions.hex_db.hex_13.Def_RH1E6S09_D040_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0324 : RS5.BandZeros ((37531049963 : ℝ) / 65536) ((37535620146 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0324.s0 RH1E6S09_0324.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0324.s0 RH1E6S09_0324.rest = RH1E6S09_0324.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0324.s0 :: RH1E6S09_0324.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0324.s0.t = ((37531049963 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0324.s0]
  have e1 : RH1E6S09_0324.sL.t = ((37535620146 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0324.sL]
  rw [e0, e1] at h
  exact h

theorem band_0325 : RS5.BandZeros ((37535620146 : ℝ) / 65536) ((37540217282 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0325.s0 RH1E6S09_0325.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0325.s0 RH1E6S09_0325.rest = RH1E6S09_0325.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0325.s0 :: RH1E6S09_0325.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0325.s0.t = ((37535620146 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0325.s0]
  have e1 : RH1E6S09_0325.sL.t = ((37540217282 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0325.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_2 : RS5.BandZeros ((37531049963 : ℝ) / 65536) ((37540217282 : ℝ) / 65536) 254 := by
  have g0 := band_0324
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0325
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37531049963 : ℝ) / 65536) ((37540217282 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_040_2 <;> assumption
