-- Prove2me | solution 1 for RH1E6S08.part_047_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:16:38.199524+00:00
-- url     : https://prove2.me/submissions/b768e2a7-e836-4f4b-bb6d-24b69ad2f8b5

import Definitions.hex_68.hex_49.Def_RH1E6S08_D047_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0382 : RS5.BandZeros ((34534165348 : ℝ) / 65536) ((34538796268 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0382.s0 RH1E6S08_0382.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0382.s0 RH1E6S08_0382.rest = RH1E6S08_0382.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0382.s0 :: RH1E6S08_0382.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0382.s0.t = ((34534165348 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0382.s0]
  have e1 : RH1E6S08_0382.sL.t = ((34538796268 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0382.sL]
  rw [e0, e1] at h
  exact h

theorem band_0383 : RS5.BandZeros ((34538796268 : ℝ) / 65536) ((34543409001 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0383.s0 RH1E6S08_0383.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0383.s0 RH1E6S08_0383.rest = RH1E6S08_0383.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0383.s0 :: RH1E6S08_0383.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0383.s0.t = ((34538796268 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0383.s0]
  have e1 : RH1E6S08_0383.sL.t = ((34543409001 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0383.sL]
  rw [e0, e1] at h
  exact h

theorem part_047_3 : RS5.BandZeros ((34534165348 : ℝ) / 65536) ((34543409001 : ℝ) / 65536) 254 := by
  have g0 := band_0382
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0383
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34534165348 : ℝ) / 65536) ((34543409001 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_047_3 <;> assumption
