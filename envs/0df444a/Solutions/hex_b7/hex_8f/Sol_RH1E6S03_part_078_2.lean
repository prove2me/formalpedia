-- Prove2me | solution 1 for RH1E6S03.part_078_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:11:11.397122+00:00
-- url     : https://prove2.me/submissions/1592c215-f3a7-44af-89bc-35ce0574dc63

import Definitions.hex_94.hex_1f.Def_RH1E6S03_D078_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0628 : RS5.BandZeros ((19459088584 : ℝ) / 65536) ((19463947183 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0628.s0 RH1E6S03_0628.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0628.s0 RH1E6S03_0628.rest = RH1E6S03_0628.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0628.s0 :: RH1E6S03_0628.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0628.s0.t = ((19459088584 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0628.s0]
  have e1 : RH1E6S03_0628.sL.t = ((19463947183 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0628.sL]
  rw [e0, e1] at h
  exact h

theorem band_0629 : RS5.BandZeros ((19463947183 : ℝ) / 65536) ((19468815234 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0629.s0 RH1E6S03_0629.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0629.s0 RH1E6S03_0629.rest = RH1E6S03_0629.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0629.s0 :: RH1E6S03_0629.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0629.s0.t = ((19463947183 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0629.s0]
  have e1 : RH1E6S03_0629.sL.t = ((19468815234 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0629.sL]
  rw [e0, e1] at h
  exact h

theorem part_078_2 : RS5.BandZeros ((19459088584 : ℝ) / 65536) ((19468815234 : ℝ) / 65536) 254 := by
  have g0 := band_0628
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0629
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19459088584 : ℝ) / 65536) ((19468815234 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_078_2 <;> assumption
