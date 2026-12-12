-- Prove2me | solution 1 for GlobalTheory.HoweSplitSmall.thetaSub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:32.633338+00:00
-- url     : https://prove2.me/submissions/46e1210e-dbcd-4416-9426-2a4bfd769798

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_a5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFullRankSubMem
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_8b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanCharacterTranslatesCoinvariantStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_8b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianSum
import Theorems.hex_d7.hex_db.Thm_GlobalTheory_HoweSplitSmall_eq_coinv_or_eq_top
import Theorems.hex_31.hex_3b.Thm_GlobalTheory_HoweSplitSmall_isSmU_inv
import Theorems.hex_95.hex_40.Thm_GlobalTheory_HoweSplitSmall_one_mem_UAt
import Theorems.hex_63.hex_e7.Thm_GlobalTheory_HoweSplitSmall_surj_herm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d5.hex_d1.Thm_GlobalTheory_T_exists_linear_witt_model_local
import Theorems.hex_ba.hex_d5.Thm_GlobalTheory_T_linear_witt_model_unitary_action
import Theorems.hex_e7.hex_2b.Thm_GlobalTheory_T_local_unitary_matrix_surjective
import Theorems.hex_5a.hex_87.Thm_GlobalTheory_T_splitPlaceCharacterComponent_smooth_unitary_conductor
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.KSplit
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweSplitSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.HoweSplitSmall
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
    {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ} (P : IsPair B M χX χW om r s r' s') (hnd : 2 * n ≤ d + 1)
    {v : Pl F} (t : E →ₐ[F] Fv F v) {N : Submodule ℂ ((Fin n × Fin d → Fv F v) → ℂ)} (hN : GlobalTheory.Published.ThetaSub om v N) :
    N = augAt om v ∨ N = SB _ := by
  obtain ⟨ι, hι⟩ := GlobalTheory.T.exists_linear_witt_model_local hP F E σ B n d X W M χX χW om r s r' s' P v t 1 1
  have act := GlobalTheory.T.linear_witt_model_unitary_action hP F E σ B n d X W M χX χW om r s r' s' P v t 1 1 ι hι
  have hex := (GlobalTheory.T.theta_action_exists hP F E σ B n d X W M χX χW om r s r' s' P v).1
  have hb := Model.IsLin.bij hι
  have hν := isSmU_inv (GlobalTheory.T.splitPlaceCharacterComponent_smooth_unitary_conductor F E χW P.hW v t).1
  have hβ := (GlobalTheory.T.splitPlaceCharacterComponent_smooth_unitary_conductor F E χX P.hX v t).1
  have haug : augAt om v ≤ SB _ := hN.1.trans hN.2.1
  have pull : ∀ Q : Submodule ℂ ((Fin n × Fin d → Fv F v) → ℂ), Q ≤ SB _ → ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
      ι φ ∈ Q.map ι → φ ∈ Q := by
    rintro Q hQ φ hφ ⟨ψ, hψ, e⟩
    rw [← hb.injOn (hQ hψ) hφ e]
    exact hψ
  have hC : Submodule.span ℂ {z | ∃ (g : GL (Fin n) (Fv F v)) (Ψ : Matrix (Fin n) (Fin d) (Fv F v) → ℂ),
      Ψ ∈ SB (Matrix (Fin n) (Fin d) (Fv F v)) ∧
        z = GlobalTheory.SplitFlip.omA (chrW χW t)⁻¹ (chrW χX t) g 1 Ψ - Ψ} ≤ (augAt om v).map ι := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, Ψ, hΨ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := hb.surjOn hΨ
    obtain ⟨x, hx, rfl⟩ := surj_herm P.base P.herm t g
    obtain ⟨φ₁, ⟨h1, H⟩, -⟩ := hex x hx 1 (one_mem_UAt _ v) φ hφ
    refine ⟨φ₁ - φ, Submodule.subset_span ⟨x, hx, φ, hφ, φ₁, h1, H, rfl⟩, ?_⟩
    rw [map_sub, act x hx 1 (one_mem_UAt _ v) φ hφ φ₁ h1 H, map_one]
  rcases eq_coinv_or_eq_top hP.bernsteinUnitaryProductIrreducible hnd hν hβ _ (N.map ι) rfl
    (hC.trans (Submodule.map_mono hN.1)) (by rintro _ ⟨φ, hφ, rfl⟩; exact hb.mapsTo (hN.2.1 hφ)) (by
      rintro h _ ⟨φ, hφ, rfl⟩
      obtain ⟨x, hx, rfl⟩ := GlobalTheory.T.local_unitary_matrix_surjective F E σ B d W r' s' P.base P.skew v t 1 h
      obtain ⟨φ₁, ⟨h1, H⟩, -⟩ := hex 1 (one_mem_UAt _ v) x hx φ (hN.2.1 hφ)
      refine ⟨φ₁, hN.2.2 x hx φ hφ φ₁ h1 H, ?_⟩
      rw [act 1 (one_mem_UAt _ v) x hx φ (hN.2.1 hφ) φ₁ h1 H, map_one]) with h | h
  · exact Or.inl (le_antisymm (fun φ hφ => pull _ haug φ (hN.2.1 hφ) (hC (h ⟨φ, hφ, rfl⟩))) hN.1)
  · exact Or.inr (le_antisymm hN.2.1 fun φ hφ => pull _ hN.2.1 φ hφ (h (hb.mapsTo hφ)))
end GlobalTheory.HoweSplitSmall
