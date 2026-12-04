-- Prove2me | solution 1 for GlobalTheory.QkNumberField.exists_definedOver_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:54.67762+00:00
-- url     : https://prove2.me/submissions/acb9e738-eb81-44e0-90d6-60dc7d979342

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_75.hex_a9.Thm_GlobalTheory_QkNumberField_definedOver_mono
import Theorems.hex_2e.hex_7f.Thm_GlobalTheory_QkNumberField_exists_definedOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {L : Type} [Field L] [Algebra (FractionRing R) L]
variable [Algebra.IsAlgebraic (FractionRing R) L]
namespace GlobalTheory.QkNumberField
theorem _root_.solution {T : Set (GtPtF D L)} (hT : T.Finite) :
    ∃ M : IntermediateField (FractionRing R) L, FiniteDimensional (FractionRing R) M ∧ ∀ g ∈ T, g ∈ definedOver D M := by
  choose M h₁ h₂ using exists_definedOver (D := D) (L := L)
  have : Finite T := hT
  exact ⟨⨆ g : T, M g, IntermediateField.finiteDimensional_iSup_of_finite, fun g hg =>
    definedOver_mono (le_iSup (fun g : T => M g) ⟨g, hg⟩) (h₂ g)⟩
end GlobalTheory.QkNumberField
