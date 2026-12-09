-- Prove2me | solution 1 for RH1E6S07.part_072_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:18:53.193856+00:00
-- url     : https://prove2.me/submissions/66ffe430-2db0-45d0-b035-ed144e13d89a

import Definitions.hex_fa.hex_5d.Def_RH1E6S07_D072_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0576 : RS5.BandZeros ((32175073564 : ℝ) / 65536) ((32179727167 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0576.s0 RH1E6S07_0576.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0576.s0 RH1E6S07_0576.rest = RH1E6S07_0576.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0576.s0 :: RH1E6S07_0576.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0576.s0.t = ((32175073564 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0576.s0]
  have e1 : RH1E6S07_0576.sL.t = ((32179727167 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0576.sL]
  rw [e0, e1] at h
  exact h

theorem band_0577 : RS5.BandZeros ((32179727167 : ℝ) / 65536) ((32184364623 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0577.s0 RH1E6S07_0577.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0577.s0 RH1E6S07_0577.rest = RH1E6S07_0577.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0577.s0 :: RH1E6S07_0577.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0577.s0.t = ((32179727167 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0577.s0]
  have e1 : RH1E6S07_0577.sL.t = ((32184364623 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0577.sL]
  rw [e0, e1] at h
  exact h

theorem part_072_0 : RS5.BandZeros ((32175073564 : ℝ) / 65536) ((32184364623 : ℝ) / 65536) 254 := by
  have g0 := band_0576
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0577
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32175073564 : ℝ) / 65536) ((32184364623 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_072_0 <;> assumption
