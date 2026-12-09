-- Prove2me | solution 1 for RH1E6S04.part_038_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:50:25.330031+00:00
-- url     : https://prove2.me/submissions/323d7fcc-0f39-42b5-b5c1-f2dedb4f8b84

import Definitions.hex_ec.hex_66.Def_RH1E6S04_D038_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0310 : RS5.BandZeros ((21160371213 : ℝ) / 65536) ((21165182786 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0310.s0 RH1E6S04_0310.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0310.s0 RH1E6S04_0310.rest = RH1E6S04_0310.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0310.s0 :: RH1E6S04_0310.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0310.s0.t = ((21160371213 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0310.s0]
  have e1 : RH1E6S04_0310.sL.t = ((21165182786 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0310.sL]
  rw [e0, e1] at h
  exact h

theorem band_0311 : RS5.BandZeros ((21165182786 : ℝ) / 65536) ((21170003747 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0311.s0 RH1E6S04_0311.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0311.s0 RH1E6S04_0311.rest = RH1E6S04_0311.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0311.s0 :: RH1E6S04_0311.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0311.s0.t = ((21165182786 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0311.s0]
  have e1 : RH1E6S04_0311.sL.t = ((21170003747 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0311.sL]
  rw [e0, e1] at h
  exact h

theorem part_038_3 : RS5.BandZeros ((21160371213 : ℝ) / 65536) ((21170003747 : ℝ) / 65536) 254 := by
  have g0 := band_0310
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0311
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21160371213 : ℝ) / 65536) ((21170003747 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_038_3 <;> assumption
