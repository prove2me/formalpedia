-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SvN.exists_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:09:29.451882+00:00
-- url     : https://prove2.me/submissions/08544259-bb7a-43e0-904b-b966bb25fc91

import Mathlib
import Definitions.hex_4e.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_EdgesRouteSmall
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_20.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPlaceTranslateCombinationLatticeIndica
import Definitions.hex_d5.hex_5b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_SiegelCompactSupport_ExistsRouteDatumTranslationCombinationGoodPlace
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_ca.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ActEEqOfConjRelated
import Theorems.hex_d6.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_SvN_cj_mem
import Theorems.hex_d2.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_SvN_cj_cj_inv
import Theorems.hex_ba.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_SvN_cj_comm
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_SvN_coords_move
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_e9.hex_b7.Thm_GlobalTheory_FockIndep_pure_mem
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_4e.hex_55.Thm_GlobalTheory_Member_Arch_mat_ext
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_NormSum_VacMove_MI_sub
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_d2.hex_ed.Thm_PositivityTheory_Member_ZakTransform_Z_psi_re
import Theorems.hex_ed.hex_bb.Thm_PositivityTheory_Member_ZakTransform_Z_trace_emb
import Theorems.hex_7e.hex_1b.Thm_PositivityTheory_Member_ZakTransform_at_iff
import Theorems.hex_81.hex_ed.Thm_PositivityTheory_Member_ZakTransform_cont_at
import Theorems.hex_8e.hex_68.Thm_PositivityTheory_Member_ZakTransform_ep_ep
import Theorems.hex_64.hex_7a.Thm_PositivityTheory_Member_ZakTransform_ep_mul
import Theorems.hex_41.hex_e5.Thm_PositivityTheory_Member_ZakTransform_ev_dot
import Theorems.hex_40.hex_c5.Thm_PositivityTheory_Member_ZakTransform_ev_ep
import Theorems.hex_91.hex_04.Thm_PositivityTheory_Member_ZakTransform_ev_symp
import Theorems.hex_ba.hex_92.Thm_PositivityTheory_Member_ZakTransform_evalEmbedding_smul
import Theorems.hex_e5.hex_6d.Thm_PositivityTheory_Member_ZakTransform_evalPoints_add
import Theorems.hex_3e.hex_23.Thm_PositivityTheory_Member_ZakTransform_exists_bump
import Theorems.hex_29.hex_82.Thm_PositivityTheory_Member_ZakTransform_good_std
import Theorems.hex_89.hex_50.Thm_PositivityTheory_Member_ZakTransform_hasSig_det
import Theorems.hex_57.hex_77.Thm_PositivityTheory_Member_ZakTransform_incM_piW
import Theorems.hex_c0.hex_d8.Thm_PositivityTheory_Member_ZakTransform_indep_pure
import Theorems.hex_c1.hex_d6.Thm_PositivityTheory_Member_ZakTransform_lift_adm
import Theorems.hex_28.hex_e3.Thm_PositivityTheory_Member_ZakTransform_lift_lift
import Theorems.hex_b0.hex_c7.Thm_PositivityTheory_Member_ZakTransform_lift_mem
import Theorems.hex_40.hex_0c.Thm_PositivityTheory_Member_ZakTransform_lift_one
import Theorems.hex_85.hex_e0.Thm_PositivityTheory_Member_ZakTransform_lift_schr
import Theorems.hex_35.hex_ac.Thm_PositivityTheory_Member_ZakTransform_lift_tens
import Theorems.hex_36.hex_14.Thm_PositivityTheory_Member_ZakTransform_map_cA_piW
import Theorems.hex_81.hex_58.Thm_PositivityTheory_Member_ZakTransform_map_smul_piW
import Theorems.hex_e4.hex_7d.Thm_PositivityTheory_Member_ZakTransform_mat_ext
import Theorems.hex_5f.hex_ae.Thm_PositivityTheory_Member_ZakTransform_offP_eq
import Theorems.hex_4c.hex_15.Thm_PositivityTheory_Member_ZakTransform_psv_apply
import Theorems.hex_e8.hex_9d.Thm_PositivityTheory_Member_ZakTransform_pure_mem
import Theorems.hex_60.hex_23.Thm_PositivityTheory_Member_ZakTransform_pure_update
import Theorems.hex_7b.hex_de.Thm_PositivityTheory_Member_ZakTransform_rest_zero
import Theorems.hex_aa.hex_63.Thm_PositivityTheory_Member_ZakTransform_schr_mem_SB
import Theorems.hex_47.hex_1e.Thm_PositivityTheory_Member_ZakTransform_schr_tens
import Theorems.hex_97.hex_8f.Thm_PositivityTheory_Member_ZakTransform_schr_zero
import Theorems.hex_b0.hex_66.Thm_PositivityTheory_Member_ZakTransform_schur
import Theorems.hex_64.hex_6f.Thm_PositivityTheory_Member_ZakTransform_spM_fst
import Theorems.hex_65.hex_de.Thm_PositivityTheory_Member_ZakTransform_spM_off
import Theorems.hex_65.hex_09.Thm_PositivityTheory_Member_ZakTransform_spM_snd
import Theorems.hex_4c.hex_12.Thm_PositivityTheory_Member_ZakTransform_stdF_mem
import Theorems.hex_cf.hex_12.Thm_PositivityTheory_Member_ZakTransform_sub_mem
import Theorems.hex_e6.hex_c0.Thm_PositivityTheory_Member_ZakTransform_tens_at
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.CompanionTheory.Ar.RT
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SvN
open Matrix
open scoped PositivityTheory.Member.ZakTransform
open PositivityTheory.Member.ZakTransform (schr_tens lift lift_tens lift_schr lift_adm lift_lift lift_one lift_mem psv psv_apply evP offP
  offP_eq evalEmbedding_smul evalPoints_add Indep indep_pure ep ep_mul ep_ep ev_ep at_iff schr_zero schr_mem_SB cont_at spM spM_fst spM_snd
  spM_off mat_ext coB ev_symp map_smul_piW map_cA_piW incM_piW ev_dot stdF stdF_mem sub sub_mem hasSig_det schur
  exists_bump rest_zero tens_at pure_update pure_mem good_std Good)
open PositivityTheory.Member.ZakTransform.Z (psi_re re trace_emb)
open GlobalTheory.EmbChart (atPlace evFin_atPlace)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (AE cA incM UA Spc Model Rep mat UAt At Rest Acts tens piW)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {v : HeightOneSpectrum (𝓞 F)} {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.CompanionTheory.Ar.SvN
theorem _root_.solution [IsTotallyReal F] (t : E →ₐ[F] Fv F v) (M : Model σ X W) (ψ : AddChar (AF F) ℂ)
    (hψ : IsCharAF F ψ) (hstd : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ) (hc : Continuous (psv v ψ)) (om : Rep σ X W)
    (hom : IsUSplitting (adeleClass F) ψ M.co (actAB (cA σ)) om)
    (e : (Matrix (Fin n) (Fin d) (Fv F v) × Matrix (Fin n) (Fin d) (Fv F v)) ≃ₗ[Fv F v] (Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v))
    (he : ∀ w w', (e w).1 ⬝ᵥ (e w').2 - (e w').1 ⬝ᵥ (e w).2 = trace (w.1 * w'.2ᵀ) - trace (w'.1 * w.2ᵀ))
    (key : ∀ w, e (coB σ X W t w, -w.map (piW t)) = evP v (M.co.e w))
    {I : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) (Fv F v) → ℂ)} {J : (Matrix (Fin n) (Fin d) (Fv F v) → ℂ) →ₗ[ℂ] ((Fin n × Fin d → Fv F v) → ℂ)}
    (hI : ∀ φ ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → Fv F v), I φ ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) (Fv F v)) ∧ J (I φ) = φ)
    (hJ : ∀ f ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) (Fv F v)), J f ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → Fv F v) ∧ I (J f) = f)
    (htr : ∀ φ ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → Fv F v), ∀ Y₀ Y, I (schr (psv v ψ) (e (Y₀, 0)) φ) Y = I φ (Y + Y₀))
    (hmod : ∀ φ ∈ GlobalTheory.WeilM.SB (Fin n × Fin d → Fv F v), ∀ Z Y, I (schr (psv v ψ) (e (0, Z)) φ) Y =
      psv v ψ (trace (Y * Zᵀ)) * I φ Y)
    (k : UA σ X.J) (g : GL (Fin n) (Fv F v)) (hk : k ∈ UAt σ X (evFin F v)) (hg : (mat k).map (piW t) = g.1) :
    ∃ a : ℂ, ∀ Φ ∈ schA F (Fin n × Fin d), om (k, 1) Φ = a • lift v (cj I J (gT g)) Φ := by
  have hS := fun (γ : GL (Fin n) (Fv F v)) φ (h : φ ∈ GlobalTheory.WeilM.SB _) => cj_mem hI hJ γ h
  have hk' : ep v • (mat k - 1) = mat k - 1 := (at_iff _).1 hk
  have e1 : ∀ u : Matrix (Fin n) (Fin d) (AE F E), actAB (cA σ) (k, (1 : UA σ W.J)) u = mat k * u := fun u =>
    (congrArg _ transpose_one).trans (Matrix.mul_one _)
  have hoff : ∀ u : Matrix (Fin n) (Fin d) (AE F E), (1 - ep v) • (mat k * u) = (1 - ep v) • u := fun u => by
    have h0 : (1 - ep v) • (mat k - 1) = 0 := by rw [sub_smul, one_smul, hk', sub_self]
    have : mat k * u = (mat k - 1) * u + u := by rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    rw [this, smul_add, ← Matrix.smul_mul, h0, Matrix.zero_mul, zero_add]
  obtain ⟨a, ha⟩ := schur F ψ hψ hstd (lift v (cj I J (gT g)⁻¹) * om (k, 1))
    (fun l hl => hom.adm _ _ (lift_adm (hS _) l hl)) fun w Φ hΦ => by
      obtain ⟨u, rfl⟩ := M.co.e.surjective w
      have h1 : om (k, 1) (schr ψ (M.co.e u) Φ) = schr ψ (M.co.e (mat k * u)) (om (k, 1) Φ) := by
        have := hom.impl (k, 1) u Φ hΦ
        rwa [e1] at this
      rw [Module.End.mul_apply, Module.End.mul_apply, h1]
      refine lift_schr ψ ?_ (fun φ hφ => ?_) (hom.pres _ Φ hΦ)
      · rw [offP_eq, offP_eq, ← map_smul, ← map_smul, hoff]
      · obtain ⟨m1, m2⟩ := coords_move (W := W) t k g hg u
        rw [← key, ← key, m1, m2]
        exact cj_comm _ hc e he hI hJ htr hmod _ hφ _ _
  refine ⟨a, fun Φ hΦ => ?_⟩
  rw [← map_smul, ← ha Φ hΦ, Module.End.mul_apply,
    lift_lift (S'' := 1) (hS _) (fun φ h => cj_cj_inv hI hJ _ h) (hom.pres _ Φ hΦ), lift_one]
end GlobalTheory.CompanionTheory.Ar.SvN
