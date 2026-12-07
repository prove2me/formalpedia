-- Prove2me | solution 3 for GlobalTheory.star_eq_complexConj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:21.617581+00:00
-- url     : https://prove2.me/submissions/4403014d-67e5-407d-9efe-2a2e6388e450

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory
universe u v
attribute [instance] HermModule.addCommGroup HermModule.module
attribute [instance] HermSpace.addCommGroup HermSpace.module HermSpace.finite
attribute [simp] IsStarFixed.star_algebraMap
variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
theorem solution (x : E) : star x = IsCMField.complexConj E x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
