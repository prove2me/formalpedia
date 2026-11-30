-- Prove2me | solution 1 for GlobalTheory.T.valuation_algEquiv_apply_eq_of_le_one_iff_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:19.957605+00:00
-- url     : https://prove2.me/submissions/4043fda1-adb6-4a11-9a9c-503c8c34308e

import Mathlib
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationMapAlgEquivEqOfLeOneIffIsIntegral
import Mathlib
import Definitions.hex_26.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationMapAlgEquivEqOfLeOneIffIsIntegralStatement
import Theorems.hex_bd.hex_f7.Thm_GlobalTheory_valuation_map_algEquiv_eq_of_le_one_iff_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R Ω : Type) [CommRing R] [Nontrivial R] [Field Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) → ∀ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ IsIntegral R x) → ∀ (g : Ω ≃ₐ[R] Ω) (x : Ω), v (g x) = v x := by
  first | exact @GlobalTheory.valuation_map_algEquiv_eq_of_le_one_iff_isIntegral | exact GlobalTheory.valuation_map_algEquiv_eq_of_le_one_iff_isIntegral | (intros; apply GlobalTheory.valuation_map_algEquiv_eq_of_le_one_iff_isIntegral <;> assumption)
end _root_.GlobalTheory.T
