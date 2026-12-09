-- Prove2me | solution 1 for RH1E6S02.part_031_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:15:21.476673+00:00
-- url     : https://prove2.me/submissions/6cc1dd27-3f0b-4252-a428-6357979097eb

import Definitions.hex_b4.hex_57.Def_RH1E6S02_D031_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0254 : RS5.BandZeros ((14382541306 : ℝ) / 65536) ((14387538370 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0254.s0 RH1E6S02_0254.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0254.s0 RH1E6S02_0254.rest = RH1E6S02_0254.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0254.s0 :: RH1E6S02_0254.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0254.s0.t = ((14382541306 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0254.s0]
  have e1 : RH1E6S02_0254.sL.t = ((14387538370 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0254.sL]
  rw [e0, e1] at h
  exact h

theorem band_0255 : RS5.BandZeros ((14387538370 : ℝ) / 65536) ((14392563824 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0255.s0 RH1E6S02_0255.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0255.s0 RH1E6S02_0255.rest = RH1E6S02_0255.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0255.s0 :: RH1E6S02_0255.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0255.s0.t = ((14387538370 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0255.s0]
  have e1 : RH1E6S02_0255.sL.t = ((14392563824 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0255.sL]
  rw [e0, e1] at h
  exact h

theorem part_031_3 : RS5.BandZeros ((14382541306 : ℝ) / 65536) ((14392563824 : ℝ) / 65536) 254 := by
  have g0 := band_0254
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0255
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14382541306 : ℝ) / 65536) ((14392563824 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_031_3 <;> assumption
