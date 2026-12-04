-- Prove2me | solution 1 for GlobalTheory.CMExistsCompare.exists_curve_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:55:23.779167+00:00
-- url     : https://prove2.me/submissions/377bb816-29ff-4aa6-bec3-82285499f26e

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_4a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmDatumFormSqrtNegDPurePeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmExistsOnOfPointCarriesObject
import Theorems.hex_10.hex_7c.Thm_GlobalTheory_CMExistsCompare_ell_sq
import Theorems.hex_20.hex_10.Thm_GlobalTheory_CM_EllConj_exists_conj_action
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
noncomputable section
open GlobalTheory GlobalTheory.CMExistsCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CMExistsCompare
theorem _root_.solution (hC : PrincipalCurve) (H : Host E) {r : ℂ} (hr : r ^ 2 = -(H.d : ℂ)) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (σ : M →+* ℂ) (ω : 𝓞 M) (C : Ell H (𝓞 M) ω),
      C.IsPrincipalAt (σ.comp (algebraMap (𝓞 M) M)) ∧ σ.comp (algebraMap (𝓞 M) M) (2 * ω - 1) = r := by
  obtain ⟨M, _, _, σ, ω, C, hp⟩ := hC E H
  have h₁ : σ.comp (algebraMap (𝓞 M) M) (2 * ω - 1) ^ 2 = r ^ 2 := by
    rw [← map_pow, ell_sq C, map_neg, map_natCast, hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h₁ with h₂ | h₂
  · exact ⟨M, inferInstance, inferInstance, σ, ω, C, hp, h₂⟩
  · obtain ⟨a, -, h₃, h₄, h₅⟩ := EllConj.exists_conj_action E H _ ω C
    refine ⟨M, inferInstance, inferInstance, σ, 1 - ω, ⟨C.P, C.dim, a, C.v, C.basis, h₃, h₄, h₅⟩, hp, ?_⟩
    rw [show 2 * (1 - ω) - 1 = -(2 * ω - 1) by ring, map_neg, h₂, neg_neg]
end GlobalTheory.CMExistsCompare
