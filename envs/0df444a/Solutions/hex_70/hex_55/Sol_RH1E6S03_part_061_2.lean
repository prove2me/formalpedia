-- Prove2me | solution 1 for RH1E6S03.part_061_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:31:43.670968+00:00
-- url     : https://prove2.me/submissions/a6a2ba97-0c9b-4746-9432-67396dfcba6c

import Definitions.hex_78.hex_08.Def_RH1E6S03_D061_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0492 : RS5.BandZeros ((18797253653 : ℝ) / 65536) ((18802118326 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0492.s0 RH1E6S03_0492.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0492.s0 RH1E6S03_0492.rest = RH1E6S03_0492.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0492.s0 :: RH1E6S03_0492.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0492.s0.t = ((18797253653 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0492.s0]
  have e1 : RH1E6S03_0492.sL.t = ((18802118326 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0492.sL]
  rw [e0, e1] at h
  exact h

theorem band_0493 : RS5.BandZeros ((18802118326 : ℝ) / 65536) ((18807011665 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0493.s0 RH1E6S03_0493.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0493.s0 RH1E6S03_0493.rest = RH1E6S03_0493.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0493.s0 :: RH1E6S03_0493.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0493.s0.t = ((18802118326 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0493.s0]
  have e1 : RH1E6S03_0493.sL.t = ((18807011665 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0493.sL]
  rw [e0, e1] at h
  exact h

theorem part_061_2 : RS5.BandZeros ((18797253653 : ℝ) / 65536) ((18807011665 : ℝ) / 65536) 254 := by
  have g0 := band_0492
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0493
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18797253653 : ℝ) / 65536) ((18807011665 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_061_2 <;> assumption
