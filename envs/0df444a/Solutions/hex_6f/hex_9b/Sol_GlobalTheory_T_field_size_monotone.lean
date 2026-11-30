-- Prove2me | solution 1 for GlobalTheory.T.field_size_monotone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:09:51.222617+00:00
-- url     : https://prove2.me/submissions/bcfebc08-047b-4d6f-bf47-8ffda2e47990

import Mathlib
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_a2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotoneStatement
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_FieldSize_sz_mono_and_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (F : IntermediateField ℚ ℂ) (a b a' b' : ℝ), Sz F a b → a ≤ a' → b ≤ b' → Sz F a' b') ∧ ∀ (F F' : IntermediateField ℚ ℂ) (a b : ℝ), F ≤ F' → Sz F' a b → Sz F a b := by
  first | exact @GlobalTheory.FieldSize.sz_mono_and_of_le | exact GlobalTheory.FieldSize.sz_mono_and_of_le | (intros; apply GlobalTheory.FieldSize.sz_mono_and_of_le <;> assumption)
end _root_.GlobalTheory.T
