-- Prove2me | solution 1 for RH1E6S11.part_007_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:26:21.174839+00:00
-- url     : https://prove2.me/submissions/78c74880-7c00-48b5-a5c5-9949943e01dd

import Definitions.hex_b5.hex_23.Def_RH1E6S11_D007_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0062 : RS5.BandZeros ((42879122363 : ℝ) / 65536) ((42883639833 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0062.s0 RH1E6S11_0062.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0062.s0 RH1E6S11_0062.rest = RH1E6S11_0062.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0062.s0 :: RH1E6S11_0062.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0062.s0.t = ((42879122363 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0062.s0]
  have e1 : RH1E6S11_0062.sL.t = ((42883639833 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0062.sL]
  rw [e0, e1] at h
  exact h

theorem band_0063 : RS5.BandZeros ((42883639833 : ℝ) / 65536) ((42888175082 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0063.s0 RH1E6S11_0063.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0063.s0 RH1E6S11_0063.rest = RH1E6S11_0063.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0063.s0 :: RH1E6S11_0063.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0063.s0.t = ((42883639833 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0063.s0]
  have e1 : RH1E6S11_0063.sL.t = ((42888175082 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0063.sL]
  rw [e0, e1] at h
  exact h

theorem part_007_3 : RS5.BandZeros ((42879122363 : ℝ) / 65536) ((42888175082 : ℝ) / 65536) 254 := by
  have g0 := band_0062
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0063
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42879122363 : ℝ) / 65536) ((42888175082 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_007_3 <;> assumption
