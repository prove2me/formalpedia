-- Prove2me | solution 1 for GlobalTheory.TorusQuotientGlue.isOpenImmersion_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:25.589166+00:00
-- url     : https://prove2.me/submissions/abdff2db-43df-4a1c-813f-9a289140f06f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Definitions.hex_e9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosetsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Theorems.hex_43.hex_48.Thm_GlobalTheory_TorusQuotientGlue_goodOpen_basicOpen
import Theorems.hex_38.hex_ce.Thm_GlobalTheory_TorusQuotientGlue_graded_of_goodOpen
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_TorusQuotientLift_Graded_isLocalization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientGlue
open GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.AffineThickening
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {i : splitTorus S X ⟶ G}
namespace GlobalTheory.TorusQuotientGlue
theorem _root_.solution [IsMonHom i] {U : G.left.Opens} (hU : GoodOpen i U) (a : wtZero i U)
    (W : G.left.Opens) (e : W = G.left.basicOpen a.1) (h : W ≤ U) :
    IsOpenImmersion (Spec.map ((invPresheaf i).map (homOfLE h).op)) := by
  have hW : GoodOpen i W := by
    rw [e]
    exact goodOpen_basicOpen hU a.2
  have key : ∀ {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (r : R),
      (letI := f.toAlgebra; IsLocalization.Away r T) → IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) :=
    fun {R T} _ _ f r hr => by
      letI := f.toAlgebra
      exact IsOpenImmersion.of_isLocalization (S := T) r
  exact key _ a ((graded_of_goodOpen hU).isLocalization hU.1 a W h e (graded_of_goodOpen hW))
end GlobalTheory.TorusQuotientGlue
