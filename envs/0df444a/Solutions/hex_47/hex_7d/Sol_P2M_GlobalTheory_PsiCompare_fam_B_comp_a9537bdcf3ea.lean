-- Prove2me | solution 1 for P2M_GlobalTheory_PsiCompare_fam_B_comp_a9537bdcf3ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:48:52.238837+00:00
-- url     : https://prove2.me/submissions/928d1ca1-c042-4ba5-99fd-fb1aa3082bc7

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Theorems.hex_18.hex_a0.Thm_GlobalTheory_PsiCompare_cP_comp
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PsiCompare
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PsiCompare
theorem _root_.solution {D D' : DegPre R} (Φ : D'.P.A ⟶ D.P.A) [IsMonHom Φ] {x : D'.X} {x' : D.X}
    (hc : D'.c x ≫ Φ = D.c x') (κ : Fin 4) : D'.famφB x κ ≫ Φ.left = Φ.left ≫ D.famφB x' κ := by
  fin_cases κ
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine congrArg (fun q : D'.P.A ⟶ D.P.A => q.left)
      (show (𝟙 _ * cP D' _ x) ≫ Φ = Φ ≫ (𝟙 _ * cP D _ x') from ?_)
    rw [MonObj.mul_comp, MonObj.comp_mul, cP_comp Φ hc, comp_cP, Category.id_comp, Category.comp_id]
  · refine congrArg (fun q : D'.P.A ⟶ D.P.A => q.left) (show cP D' _ x ≫ Φ = Φ ≫ cP D _ x' from ?_)
    rw [cP_comp Φ hc, comp_cP]
  · refine congrArg (fun q : D'.P.A ⟶ D.P.A => q.left) (show 1 ≫ Φ = Φ ≫ 1 from ?_)
    rw [MonObj.one_comp, MonObj.comp_one]
end GlobalTheory.PsiCompare
