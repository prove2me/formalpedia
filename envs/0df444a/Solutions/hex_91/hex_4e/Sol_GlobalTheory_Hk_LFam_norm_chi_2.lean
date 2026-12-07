-- Prove2me | solution 2 for GlobalTheory.Hk.LFam.norm_chi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:07.568786+00:00
-- url     : https://prove2.me/submissions/1d52a976-9766-490a-a95b-256c650bab2c

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_eb.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpSumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk
theorem solution (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) (g : 𝓕.G) : ‖χ g‖ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
