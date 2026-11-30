-- Prove2me | solution 1 for GlobalTheory.PullIso.exists_of_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:08:20.973943+00:00
-- url     : https://prove2.me/submissions/44b253aa-e557-483a-9b4f-cb971d4f9b44

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open GlobalTheory.PullIso
open CubeValues SymmetricSemicharacter ComplexPoints
variable {X : Scheme.{0}}
namespace GlobalTheory.PullIso
theorem _root_.solution (x : Sp ℂ ⟶ X) {I : Type*} (U : I → X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ (⨆ i, U i)) :
    ∃ i, ⊤ ≤ x ⁻¹ᵁ U i := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (((valueRules X x).1 _).1 h)
  exact ⟨i, ((valueRules X x).1 _).2 hi⟩
end GlobalTheory.PullIso
