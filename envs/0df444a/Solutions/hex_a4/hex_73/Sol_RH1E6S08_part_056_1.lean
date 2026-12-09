-- Prove2me | solution 1 for RH1E6S08.part_056_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:40:50.052405+00:00
-- url     : https://prove2.me/submissions/4ebcd115-83d3-4b35-bce2-f75402df3d10

import Definitions.hex_f0.hex_86.Def_RH1E6S08_D056_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0450 : RS5.BandZeros ((34847713443 : ℝ) / 65536) ((34852329742 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0450.s0 RH1E6S08_0450.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0450.s0 RH1E6S08_0450.rest = RH1E6S08_0450.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0450.s0 :: RH1E6S08_0450.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0450.s0.t = ((34847713443 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0450.s0]
  have e1 : RH1E6S08_0450.sL.t = ((34852329742 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0450.sL]
  rw [e0, e1] at h
  exact h

theorem band_0451 : RS5.BandZeros ((34852329742 : ℝ) / 65536) ((34856947874 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0451.s0 RH1E6S08_0451.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0451.s0 RH1E6S08_0451.rest = RH1E6S08_0451.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0451.s0 :: RH1E6S08_0451.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0451.s0.t = ((34852329742 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0451.s0]
  have e1 : RH1E6S08_0451.sL.t = ((34856947874 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0451.sL]
  rw [e0, e1] at h
  exact h

theorem part_056_1 : RS5.BandZeros ((34847713443 : ℝ) / 65536) ((34856947874 : ℝ) / 65536) 254 := by
  have g0 := band_0450
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0451
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34847713443 : ℝ) / 65536) ((34856947874 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_056_1 <;> assumption
