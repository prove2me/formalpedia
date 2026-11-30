-- Prove2me | solution 1 for GlobalTheory.T.map_different_le_different_sup_intermediateField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:57:18.787282+00:00
-- url     : https://prove2.me/submissions/d1b64b8a-56aa-4fda-a5b1-3575b28c3b69

import Mathlib
import Definitions.hex_6a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MapDifferentLeDifferentSupIntermediateField
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_90.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MapDifferentLeDifferentSupIntermediateFieldStatement
import Theorems.hex_cc.hex_0e.Thm_GlobalTheory_DiffBaseChange_map_different_le_sup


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
theorem _root_.solution : ∀ (F F' : IntermediateField ℚ ℂ) [NumberField F] [NumberField F'] [NumberField ↥(F ⊔ F')], letI : Algebra F ↥(F ⊔ F') := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra; (differentIdeal ℤ (𝓞 F')).map (RingOfIntegers.mapRingHom (IntermediateField.inclusion (le_sup_right : F' ≤ F ⊔ F')).toRingHom) ≤ differentIdeal (𝓞 F) (𝓞 ↥(F ⊔ F')) := by
  first | exact @GlobalTheory.DiffBaseChange.map_different_le_sup | exact GlobalTheory.DiffBaseChange.map_different_le_sup | (intros; apply GlobalTheory.DiffBaseChange.map_different_le_sup <;> assumption)
end _root_.GlobalTheory.T
