-- Prove2me | solution 1 for RH1E6S11.part_010_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:31:59.770729+00:00
-- url     : https://prove2.me/submissions/71b3e022-b4d7-4848-8500-a0946b3bd943

import Definitions.hex_b6.hex_be.Def_RH1E6S11_D010_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0084 : RS5.BandZeros ((42978666455 : ℝ) / 65536) ((42983209743 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0084.s0 RH1E6S11_0084.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0084.s0 RH1E6S11_0084.rest = RH1E6S11_0084.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0084.s0 :: RH1E6S11_0084.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0084.s0.t = ((42978666455 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0084.s0]
  have e1 : RH1E6S11_0084.sL.t = ((42983209743 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0084.sL]
  rw [e0, e1] at h
  exact h

theorem band_0085 : RS5.BandZeros ((42983209743 : ℝ) / 65536) ((42987726266 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0085.s0 RH1E6S11_0085.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0085.s0 RH1E6S11_0085.rest = RH1E6S11_0085.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0085.s0 :: RH1E6S11_0085.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0085.s0.t = ((42983209743 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0085.s0]
  have e1 : RH1E6S11_0085.sL.t = ((42987726266 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0085.sL]
  rw [e0, e1] at h
  exact h

theorem part_010_2 : RS5.BandZeros ((42978666455 : ℝ) / 65536) ((42987726266 : ℝ) / 65536) 254 := by
  have g0 := band_0084
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0085
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42978666455 : ℝ) / 65536) ((42987726266 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_010_2 <;> assumption
