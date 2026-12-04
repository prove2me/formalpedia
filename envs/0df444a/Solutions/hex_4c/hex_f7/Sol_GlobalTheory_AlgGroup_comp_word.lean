-- Prove2me | solution 1 for GlobalTheory.AlgGroup.comp_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:38:34.884014+00:00
-- url     : https://prove2.me/submissions/5936bdb6-6e6e-4b9c-b329-312fbaf6b25e

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_91.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfThickeningPoints
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Theorems.hex_ef.hex_b7.Thm_GlobalTheory_AlgGroup_map_lift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.AlgGroup
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Seesaw
namespace GlobalTheory.AlgGroup
theorem _root_.solution {κ : Type} {S : Scheme.{0}} {G T T' : Over S} [GrpObj G] (U : T' ⟶ T) (x : κ → (T ⟶ G))
    (x' : κ → (T' ⟶ G)) (hx : ∀ i, U ≫ x i = x' i) (w : FreeGroup κ) :
    U.left ≫ (FreeGroup.lift x w).left = (FreeGroup.lift x' w).left := by
  have h : preHom U (FreeGroup.lift x w) = FreeGroup.lift x' w := by
    rw [map_lift]
    exact congrArg (fun z => FreeGroup.lift z w) (funext hx)
  generalize FreeGroup.lift x w = a at h
  generalize FreeGroup.lift x' w = a' at h
  subst h
  rfl
end GlobalTheory.AlgGroup
