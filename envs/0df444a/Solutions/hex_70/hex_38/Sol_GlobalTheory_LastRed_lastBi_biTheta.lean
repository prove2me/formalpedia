-- Prove2me | solution 1 for GlobalTheory.LastRed.lastBi_biTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:59:24.591489+00:00
-- url     : https://prove2.me/submissions/00254047-8145-419b-b24c-bbb0ab3e4fff

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_24.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutesStatement
import Definitions.hex_5e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionMixedCoordsRankZero
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_be.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittHyperbolicRankZeroProjMulEmb
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_61.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegral
import Theorems.hex_76.hex_50.Thm_GlobalTheory_LastRed_biTheta_of_maps
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_7e.hex_f6.Thm_GlobalTheory_LinkKappa_kappa_props
import Theorems.hex_30.hex_67.Thm_GlobalTheory_MixModel_OrthDec_continuous_resS_symm
import Theorems.hex_08.hex_97.Thm_GlobalTheory_MixModel_OrthDec_continuous_resT
import Theorems.hex_31.hex_a4.Thm_GlobalTheory_MixModel_OrthDec_resS_symm_apply
import Theorems.hex_0e.hex_58.Thm_GlobalTheory_MixModel_OrthDec_symplOH_resS
import Theorems.hex_2e.hex_4c.Thm_GlobalTheory_MixModel_OrthDec_symplOH_resT
import Theorems.hex_0f.hex_8b.Thm_GlobalTheory_MixModel_map_mul_eq_zero_left
import Theorems.hex_ac.hex_75.Thm_GlobalTheory_MixModel_map_mul_eq_zero_right
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LastRed
variable {D : D7}
namespace GlobalTheory.LastRed
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (V₀ A L S X T L'' : HSp D) (o : OrthDec V₀ A L) (o'' : OrthDec X T L'') (τ : Matrix (Fin L.rank) (Fin L''.rank) D.host.E), τᴴ ⬝ (L.gram ⬝ τ) = (-(D.host.xi0 * star D.host.xi0)) • L''.gram → ∀ (Ξ : WO V₀ S → ℂ) (Φ₂ : WO S T → ℂ), IsThetaFunO ψ V₀ S Ξ → IsThetaFunO ψ S T Φ₂ → IsBiTheta ψ A S X (lastBi o o'' τ Ξ Φ₂) := by
  intro D ψ V₀ A L S X T L'' o o'' τ hτ Ξ Φ₂ hΞ hΦ
  obtain ⟨kadd, kc, kr, -, ks, kz⟩ := GlobalTheory.LinkKappa.kappa_props D L L'' S τ (-1)
    (by rw [hτ]; congr 1; push_cast; ring) (kap τ S) (fun _ => rfl)
  let κ : WO S L'' →+ WO L S := AddMonoidHom.mk' (kap τ S) kadd
  let a : WO A S →+ WO V₀ S := (o.resS S).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  let q : WO S X →+ WO S L'' := (AddMonoidHom.snd _ _).comp (o''.resT S).toAddMonoidHom
  let b : WO S X →+ WO V₀ S := (o.resS S).symm.toAddMonoidHom.comp ((AddMonoidHom.inr _ _).comp (κ.comp q))
  let p : WO S X →+ WO S T := (AddMonoidHom.fst _ _).comp (o''.resT S).toAddMonoidHom
  have ha : ∀ u, a u = u ⬝ o.pA := fun u => by
    show (o.resS S).symm (u, 0) = _
    rw [o.resS_symm_apply, Matrix.zero_mul, add_zero]
  have hb : ∀ v, b v = kap τ S (o''.pB ⬝ v) ⬝ o.pB := fun v => by
    show (o.resS S).symm (0, kap τ S (o''.pB ⬝ v)) = _
    rw [o.resS_symm_apply, Matrix.zero_mul, zero_add]
  have hp : ∀ v, p v = o''.pA ⬝ v := fun _ => rfl
  have hab : ∀ u v, a u + b v = (o.resS S).symm (u, kap τ S (o''.resT S v).2) := fun u v => by
    rw [ha, hb]; rfl
  have e : lastBi o o'' τ Ξ Φ₂ = fun u v => Φ₂ (p v) * Ξ (a u + b v) := by
    funext u v
    rw [hab]; rfl
  rw [e]
  refine biTheta_of_maps a b p ?_ ?_ ?_ (fun γ => ?_) (fun γ => ?_) (fun γ => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun u v u' v' => ?_) hΞ hΦ
  · exact (o.continuous_resS_symm S).comp (continuous_id.prodMk continuous_const)
  · exact (o.continuous_resS_symm S).comp (continuous_const.prodMk
      (kc.comp (continuous_snd.comp (o''.continuous_resT S))))
  · exact continuous_fst.comp (o''.continuous_resT S)
  · obtain ⟨γ', h⟩ := ratMx_mul (rat_mem γ) (rat_mem o.qA)
    exact ⟨γ', (ha _).trans h.symm⟩
  · obtain ⟨γ', h⟩ := ratMx_mul (kr _ (ratMx_mul (rat_mem o''.qB) (rat_mem γ))) (rat_mem o.qB)
    exact ⟨γ', (hb _).trans h.symm⟩
  · obtain ⟨γ', h⟩ := ratMx_mul (rat_mem o''.qA) (rat_mem γ)
    exact ⟨γ', (hp _).trans h.symm⟩
  · rw [ha]; exact map_mul_eq_zero_left _ hx _
  · rw [hb]; exact map_mul_eq_zero_left _ ((kz _).2 (map_mul_eq_zero_right _ _ hx)) _
  · rw [hp]; exact map_mul_eq_zero_right _ _ hx
  · rw [ha]; exact map_mul_eq_zero_left _ hx _
  · rw [hb]; exact map_mul_eq_zero_left _ ((kz _).1 (map_mul_eq_zero_right _ _ hx)) _
  · rw [hp]; exact map_mul_eq_zero_right _ _ hx
  · have k : ∀ w w', symplOH L S (kap τ S w) (kap τ S w') = symplOH S L'' w w' := fun w w' => by
      rw [symplOH, symplOH, ks]; push_cast; ring
    rw [hab, hab, o.symplOH_resS, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, o''.symplOH_resT S v v', k]
    show symplOH S T (o''.resT S v).1 (o''.resT S v').1 + _ = _
    ring
end GlobalTheory.LastRed
