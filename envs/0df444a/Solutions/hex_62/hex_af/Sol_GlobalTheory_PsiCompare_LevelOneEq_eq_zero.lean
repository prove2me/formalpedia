-- Prove2me | solution 1 for GlobalTheory.PsiCompare.LevelOneEq.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:55:40.661153+00:00
-- url     : https://prove2.me/submissions/a99294bb-2dd3-4939-8f87-1ea32231257b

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
import Theorems.hex_da.hex_06.Thm_GlobalTheory_IntegralExpansion_prB_app_injective
import Theorems.hex_09.hex_3b.Thm_GlobalTheory_PullIntegral_prB_app_injective
import Theorems.hex_c2.hex_34.Thm_GlobalTheory_PullIntegral_sec_ext_of_inj
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_ThetaScalar_eq_zero_of_germ
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_ThetaScalar_sval_eq_zero
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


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
namespace LevelOneEq
theorem _root_.solution {D : DegPre R} {f : ∀ α : D.X, D.SecB 1 α} (h : LevelOneEq D f)
    [IsIntegral (DegPre.BF D (FractionRing R)).left] (z : (DegPre.BF D (FractionRing R)).left) {J}
    (hJ : Good D.P.L z J) (h0 : sval (f 0) (DegPre.prB D (FractionRing R)).left z J = 0) (mu : D.X) (j) :
    (f mu).f j = 0 := by
  have hL := D.P.isLB
  have inj := PullIntegral.prB_app_injective D (FractionRing R)
  have ext : ∀ α, (∀ y J, Good D.P.L y J → sval (f α) (DegPre.prB D (FractionRing R)).left y J = 0) →
      ∀ j, (f α).f j = 0 := fun α H j =>
    PullIntegral.sec_ext_of_inj hL _ inj (s' := SecOps.secZero) (fun y J hJ => by
      rw [Category.id_comp, H y J hJ]
      exact (ThetaScalar.sval_eq_zero SecOps.secZero (fun _ => rfl) _ y hJ).symm) j
  have e₀ := ThetaScalar.eq_zero_of_germ (H1.SectionArithmetic.pullSec (f 0) (DegPre.prB D (FractionRing R)).left) z hJ
    (by rw [H1.SectionArithmetic.sval_pullSec _ _ _ z hJ, Category.id_comp, h0])
  have e₁ : ∀ j, (f 0).f j = 0 := ext 0 fun y J hJ => by
    have := ThetaScalar.sval_eq_zero _ e₀ (𝟙 _) y hJ
    rwa [H1.SectionArithmetic.sval_pullSec _ _ _ y hJ, Category.id_comp] at this
  refine ext mu (fun y J hJ => ?_) j
  rw [h mu 0 rfl _ (fst _ _) _ y J hJ, ThetaScalar.sval_eq_zero _ e₁ _ y hJ, MulZeroClass.zero_mul]
end LevelOneEq
end GlobalTheory.PsiCompare
