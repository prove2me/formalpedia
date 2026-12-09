-- Prove2me | solution 1 for RH1E6S05.part_081_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:30:48.778536+00:00
-- url     : https://prove2.me/submissions/01dfb9f2-60b8-49c2-ad53-753219a14d44

import Definitions.hex_4e.hex_e9.Def_RH1E6S05_D081_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0652 : RS5.BandZeros ((26039378939 : ℝ) / 65536) ((26044118840 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0652.s0 RH1E6S05_0652.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0652.s0 RH1E6S05_0652.rest = RH1E6S05_0652.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0652.s0 :: RH1E6S05_0652.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0652.s0.t = ((26039378939 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0652.s0]
  have e1 : RH1E6S05_0652.sL.t = ((26044118840 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0652.sL]
  rw [e0, e1] at h
  exact h

theorem band_0653 : RS5.BandZeros ((26044118840 : ℝ) / 65536) ((26048858663 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0653.s0 RH1E6S05_0653.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0653.s0 RH1E6S05_0653.rest = RH1E6S05_0653.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0653.s0 :: RH1E6S05_0653.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0653.s0.t = ((26044118840 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0653.s0]
  have e1 : RH1E6S05_0653.sL.t = ((26048858663 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0653.sL]
  rw [e0, e1] at h
  exact h

theorem part_081_2 : RS5.BandZeros ((26039378939 : ℝ) / 65536) ((26048858663 : ℝ) / 65536) 254 := by
  have g0 := band_0652
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0653
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((26039378939 : ℝ) / 65536) ((26048858663 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_081_2 <;> assumption
