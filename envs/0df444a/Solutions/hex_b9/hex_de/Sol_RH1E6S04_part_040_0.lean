-- Prove2me | solution 1 for RH1E6S04.part_040_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:55:21.466175+00:00
-- url     : https://prove2.me/submissions/ee30aef7-901a-45b2-ab28-24a9a906cafe

import Definitions.hex_45.hex_a1.Def_RH1E6S04_D040_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0320 : RS5.BandZeros ((21208577285 : ℝ) / 65536) ((21213397337 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0320.s0 RH1E6S04_0320.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0320.s0 RH1E6S04_0320.rest = RH1E6S04_0320.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0320.s0 :: RH1E6S04_0320.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0320.s0.t = ((21208577285 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0320.s0]
  have e1 : RH1E6S04_0320.sL.t = ((21213397337 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0320.sL]
  rw [e0, e1] at h
  exact h

theorem band_0321 : RS5.BandZeros ((21213397337 : ℝ) / 65536) ((21218226775 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0321.s0 RH1E6S04_0321.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0321.s0 RH1E6S04_0321.rest = RH1E6S04_0321.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0321.s0 :: RH1E6S04_0321.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0321.s0.t = ((21213397337 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0321.s0]
  have e1 : RH1E6S04_0321.sL.t = ((21218226775 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0321.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_0 : RS5.BandZeros ((21208577285 : ℝ) / 65536) ((21218226775 : ℝ) / 65536) 254 := by
  have g0 := band_0320
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0321
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21208577285 : ℝ) / 65536) ((21218226775 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_040_0 <;> assumption
