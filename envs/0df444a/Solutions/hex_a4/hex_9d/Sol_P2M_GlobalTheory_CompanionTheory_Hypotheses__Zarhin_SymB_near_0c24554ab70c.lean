-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_near_0c24554ab70c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:15.523399+00:00
-- url     : https://prove2.me/submissions/6772a2e0-7a99-4276-b967-a3daabc2abda

import Mathlib
import Definitions.hex_7b.hex_09.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_IsPolarisationOfRelAmple
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFibres
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StrictModelTranslatesTwistCompatible
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_a4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationIntegersRankOneStatement
import Definitions.hex_7e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HenselianAlgClosedResidueStatement
import Definitions.hex_61.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenericPointOpenImmersionStatement
import Definitions.hex_0b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SectionThroughClosedPointStatement
import Definitions.hex_b4.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardMayerVietorisExtendStatement
import Definitions.hex_c8.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardGenericFibreInjectiveStatement
import Definitions.hex_6a.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardGenericTrivialNearSpecialStatement
import Definitions.hex_6f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfSamePolarizationStatement
import Definitions.hex_95.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfCls
import Theorems.hex_53.hex_83.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_transl_id_7cbfaee80d38
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_de.hex_bb.Thm_GlobalTheory_AbDual_exists_pull_eq_zero
import Theorems.hex_08.hex_59.Thm_GlobalTheory_AbDual_pull_eq_zero_of_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_69.hex_da.Thm_GlobalTheory_DeRham_IsPolForm_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_PrimitiveOverValuationRing_pull_eq_zero_of_mem
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_0a.hex_d7.Thm_GlobalTheory_T_henselian_alg_closed_residue
import Theorems.hex_77.hex_97.Thm_GlobalTheory_T_picard_generic_trivial_near_special
import Theorems.hex_8f.hex_a4.Thm_GlobalTheory_T_section_through_closed_point
import Theorems.hex_e6.hex_4c.Thm_GlobalTheory_ThetaExtend_pic_local
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB
theorem _root_.solution : ∀ (C : Type) [Field C] [IsAlgClosed C] (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Ring.DimensionLEOne R]
    [Algebra R C] [IsFractionRing R C] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (c : Pic (A ⊗ A).left)
    (l : Pic ((Over.pullback (spMap (algebraMap R C))).obj A).left),
    pull (sqToBase A (spMap (algebraMap R C))) c = lam l (fst _ _) (snd _ _) →
    ∀ y : A.left, IsClosed {y} → A.hom y = IsLocalRing.closedPoint R →
      ∃ V : A.left.Opens, y ∈ V ∧ pull (jj A (spMap (algebraMap R C)) ⁻¹ᵁ V).ι l = 0 := by
  intro C _ _ R _ _ _ _ _ _ A _ hA c l h y hy hyc
  obtain ⟨hH, hk⟩ := GlobalTheory.T.henselian_alg_closed_residue C R
  haveI := hA.comm
  have hs₀ := hA.smooth
  obtain ⟨V₀, hV₀, e₀⟩ := GlobalTheory.T.picard_generic_trivial_near_special C R A hA l
  obtain ⟨b₀, hb₀⟩ := (GlobalTheory.T.section_through_closed_point R A hs₀).2 V₀ hV₀
  obtain ⟨b, hb⟩ := (GlobalTheory.T.section_through_closed_point R A hs₀).1 y hy hyc
  let d : 𝟙_ (Over (Sp R)) ⟶ A := b⁻¹ * b₀
  obtain ⟨τ, hτ, hl⟩ := transl_id A (spMap (algebraMap R C)) (fun c ↦ GlobalTheory.ThetaExtend.pic_local c) c l h d
  have hbd : b ≫ GlobalTheory.PolTranslate.transl d = b₀ := by
    rw [GlobalTheory.PolTranslate.transl, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (b ≫ toUnit A) (𝟙 _), Category.id_comp, mul_inv_cancel_left]
  obtain ⟨V₂, hy₂, e₂⟩ := exists_pull_eq_zero (pull (lift (𝟙 A) (toUnit A ≫ d)).left c) y
  refine ⟨(GlobalTheory.PolTranslate.transl d).left ⁻¹ᵁ V₀ ⊓ V₂, ⟨?_, hy₂⟩, ?_⟩
  · show (GlobalTheory.PolTranslate.transl d).left y ∈ V₀
    have e : (GlobalTheory.PolTranslate.transl d).left (b.left (IsLocalRing.closedPoint R)) =
        (b ≫ GlobalTheory.PolTranslate.transl d).left (IsLocalRing.closedPoint R) := by
      rw [Over.comp_left]; rfl
    rw [← hb, e, hbd]
    exact hb₀
  · set W := jj A (spMap (algebraMap R C)) ⁻¹ᵁ ((GlobalTheory.PolTranslate.transl d).left ⁻¹ᵁ V₀ ⊓ V₂) with hW
    have t₁ : pull W.ι (pull τ l) = 0 := by
      rw [← pull_comp]
      refine pull_eq_zero_of_mem (jj A (spMap (algebraMap R C)) ⁻¹ᵁ V₀) (W.ι ≫ τ) (fun z ↦ ?_) e₀
      show jj A (spMap (algebraMap R C)) ((W.ι ≫ τ) z) ∈ V₀
      rw [← Scheme.Hom.comp_apply, Category.assoc, hτ, ← Category.assoc, Scheme.Hom.comp_apply]
      exact (show _ ∈ (GlobalTheory.PolTranslate.transl d).left ⁻¹ᵁ V₀ ⊓ V₂ from z.2).1
    have t₂ : pull W.ι (pull (jj A (spMap (algebraMap R C))) (pull (lift (𝟙 A) (toUnit A ≫ d)).left c)) = 0 := by
      rw [← pull_comp]
      exact pull_eq_zero_of_mem V₂ (W.ι ≫ jj A (spMap (algebraMap R C)))
        (fun z ↦ (show _ ∈ (GlobalTheory.PolTranslate.transl d).left ⁻¹ᵁ V₀ ⊓ V₂ from z.2).2) e₂
    calc pull W.ι l = pull W.ι (pull τ l - pull (jj A (spMap (algebraMap R C)))
          (pull (lift (𝟙 A) (toUnit A ≫ d)).left c)) := congrArg _ hl
      _ = 0 := by rw [map_sub, t₁, t₂, sub_zero]
end GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB
