-- Prove2me | solution 3 for GlobalTheory.ringOfIntegers_star_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:00.255205+00:00
-- url     : https://prove2.me/submissions/46c626fe-256d-411c-9ff3-5c23b8521098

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
variable {E}
theorem solution (x : 𝓞 E) : star x = IsCMField.ringOfIntegersComplexConj E x := by 
  rfl
