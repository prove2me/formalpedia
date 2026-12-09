-- Prove2me | solution 1 for RH1E6S08.part_077_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:36:12.902138+00:00
-- url     : https://prove2.me/submissions/69b6ca43-6324-4e36-b03e-b6ea3639e730

import Definitions.hex_ba.hex_cf.Def_RH1E6S08_D077_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0620 : RS5.BandZeros ((35630500609 : ℝ) / 65536) ((35635117320 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0620.s0 RH1E6S08_0620.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0620.s0 RH1E6S08_0620.rest = RH1E6S08_0620.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0620.s0 :: RH1E6S08_0620.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0620.s0.t = ((35630500609 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0620.s0]
  have e1 : RH1E6S08_0620.sL.t = ((35635117320 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0620.sL]
  rw [e0, e1] at h
  exact h

theorem band_0621 : RS5.BandZeros ((35635117320 : ℝ) / 65536) ((35639710399 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0621.s0 RH1E6S08_0621.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0621.s0 RH1E6S08_0621.rest = RH1E6S08_0621.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0621.s0 :: RH1E6S08_0621.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0621.s0.t = ((35635117320 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0621.s0]
  have e1 : RH1E6S08_0621.sL.t = ((35639710399 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0621.sL]
  rw [e0, e1] at h
  exact h

theorem part_077_2 : RS5.BandZeros ((35630500609 : ℝ) / 65536) ((35639710399 : ℝ) / 65536) 254 := by
  have g0 := band_0620
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0621
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35630500609 : ℝ) / 65536) ((35639710399 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_077_2 <;> assumption
