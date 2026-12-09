-- Prove2me | solution 1 for RH1E6S10.part_008_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:42:35.242181+00:00
-- url     : https://prove2.me/submissions/06be5188-769e-44ba-8879-6e24a32fce10

import Definitions.hex_2f.hex_86.Def_RH1E6S10_D008_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0064 : RS5.BandZeros ((39613396064 : ℝ) / 65536) ((39617971636 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0064.s0 RH1E6S10_0064.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0064.s0 RH1E6S10_0064.rest = RH1E6S10_0064.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0064.s0 :: RH1E6S10_0064.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0064.s0.t = ((39613396064 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0064.s0]
  have e1 : RH1E6S10_0064.sL.t = ((39617971636 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0064.sL]
  rw [e0, e1] at h
  exact h

theorem band_0065 : RS5.BandZeros ((39617971636 : ℝ) / 65536) ((39622529218 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0065.s0 RH1E6S10_0065.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0065.s0 RH1E6S10_0065.rest = RH1E6S10_0065.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0065.s0 :: RH1E6S10_0065.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0065.s0.t = ((39617971636 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0065.s0]
  have e1 : RH1E6S10_0065.sL.t = ((39622529218 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0065.sL]
  rw [e0, e1] at h
  exact h

theorem part_008_0 : RS5.BandZeros ((39613396064 : ℝ) / 65536) ((39622529218 : ℝ) / 65536) 254 := by
  have g0 := band_0064
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0065
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39613396064 : ℝ) / 65536) ((39622529218 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_008_0 <;> assumption
