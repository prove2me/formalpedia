-- Prove2me | solution 1 for relu_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:22:40.481986+00:00
-- url     : https://prove2.me/submissions/bc9f02fe-2731-47de-8fb0-b0967a2b3fc9

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_17.hex_81.Thm_relu_zero
import Theorems.hex_ac.hex_79.Thm_proj_relu

set_option autoImplicit true
open Function
open Set
theorem _root_.solution {x : NNReal} : (relu x.toReal) = x := by
  by_cases h0 : x = 0
  · rw [h0]
    simp only [NNReal.coe_zero]
    rw [relu_zero]
  · have : x > 0 := by exact pos_iff_ne_zero.mpr h0
    refine NNReal.eq ?_
    rw [proj_relu]
    exact this
