-- Prove2me | solution 4 for GlobalTheory.star_eq_complexConj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:05.670167+00:00
-- url     : https://prove2.me/submissions/b881cbac-14df-4549-8e6b-82e2d4c6ce37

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold star; try unfold IsCMField.complexConj; first | rfl | ring | abel | norm_num | simp_all | grind)
