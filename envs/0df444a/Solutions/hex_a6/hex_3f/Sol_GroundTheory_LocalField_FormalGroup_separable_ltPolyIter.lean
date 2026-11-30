-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.separable_ltPolyIter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:59.213179+00:00
-- url     : https://prove2.me/submissions/506df5c0-cd30-4255-9062-bee88dea3889

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_f5.hex_8e.Thm_GroundTheory_LocalField_FormalGroup_valuation_lt_one_of_aeval_ltPolyIter_eq_zero
import Theorems.hex_d7.hex_61.Thm_GroundTheory_LocalField_FormalGroup_aeval_derivative_ltPolyIter_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) (n : ℕ) :
    ((ltPolyIter π n).map (algebraMap 𝒪[K] K)).Separable := by
  rw [separable_def]
  let _ := algebraicValuativeRel K (AlgebraicClosure K)
  have _ := algebraicValuativeRel_valuativeExtension K (AlgebraicClosure K)
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr fun a => ?_
  by_cases ha : valuation (AlgebraicClosure K) a < 1
  · exact Or.inr (aeval_derivative_ltPolyIter_ne_zero hπ n ha)
  · exact Or.inl fun h => ha (valuation_lt_one_of_aeval_ltPolyIter_eq_zero hπ n h)
end GroundTheory.LocalField.FormalGroup
