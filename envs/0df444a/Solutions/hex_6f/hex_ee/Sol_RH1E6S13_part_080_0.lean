-- Prove2me | solution 1 for RH1E6S13.part_080_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:41:36.521224+00:00
-- url     : https://prove2.me/submissions/caf66fe8-1466-45a4-8753-7b7b57da42a4

import Definitions.hex_6e.hex_e5.Def_RH1E6S13_D080_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0640 : RS5.BandZeros ((52008112074 : ℝ) / 65536) ((52012555318 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0640.s0 RH1E6S13_0640.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0640.s0 RH1E6S13_0640.rest = RH1E6S13_0640.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0640.s0 :: RH1E6S13_0640.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0640.s0.t = ((52008112074 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0640.s0]
  have e1 : RH1E6S13_0640.sL.t = ((52012555318 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0640.sL]
  rw [e0, e1] at h
  exact h

theorem band_0641 : RS5.BandZeros ((52012555318 : ℝ) / 65536) ((52017016057 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0641.s0 RH1E6S13_0641.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0641.s0 RH1E6S13_0641.rest = RH1E6S13_0641.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0641.s0 :: RH1E6S13_0641.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0641.s0.t = ((52012555318 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0641.s0]
  have e1 : RH1E6S13_0641.sL.t = ((52017016057 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0641.sL]
  rw [e0, e1] at h
  exact h

theorem part_080_0 : RS5.BandZeros ((52008112074 : ℝ) / 65536) ((52017016057 : ℝ) / 65536) 254 := by
  have g0 := band_0640
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0641
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52008112074 : ℝ) / 65536) ((52017016057 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_080_0 <;> assumption
