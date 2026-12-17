-- Prove2me | solution 1 for GlobalTheory.VecProd.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:06.598377+00:00
-- url     : https://prove2.me/submissions/4d0468de-74b9-4036-a849-6bf5ea6dab29

import Mathlib
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_5c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelTensorIntegralIndicator
import Definitions.hex_d1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIntegralMatrixIndicatorMemSchwartzBruh
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_e1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulEqZeroOfNePlaceStatement
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOSplitPlacesSchrodingerModelSumStatement
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorSplitPlaceSelfDualStatement
import Definitions.hex_cc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelTensorSplitPlaceLatticeIndicatorStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorLocalHomLatticeMemSchwartzBruhatStatement
import Definitions.hex_af.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeAtPlacesCongrLocalLatticesStatement
import Definitions.hex_d8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedSplitPlaceOfIsHalfConjSumStatement
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnitsStatement
import Definitions.hex_6d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinations
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_VecProd_tensorL_isModel
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_VecProd_orth_sum
import Theorems.hex_31.hex_81.Thm_GlobalTheory_VecProd_prodDat_succ
import Theorems.hex_2d.hex_de.Thm_GlobalTheory_VecProd_prodDat_isSBHalf
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_29.hex_ef.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_sum
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_LocMod_Place_tensorL_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_62.hex_99.Thm_GlobalTheory_T_isPlaceModel_tensor_splitPlaceLatticeIndicator
import Theorems.hex_44.hex_05.Thm_GlobalTheory_T_isThetaFunO_splitPlaces_schrodingerModel_sum
import Theorems.hex_fc.hex_a4.Thm_GlobalTheory_T_schwartzBruhatHalf_tensor_split_place_selfDual
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.VecProd
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {M : Lat S} {M' : Lat T}
namespace GlobalTheory.VecProd
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hM : IsSelfDualC S M) (hM' : IsSelfDualC T M') {n : ℕ}
    (L : Fin (n+1) → LocPl ψ S T M M') (hinj : Function.Injective fun i => (L i).q.v) (f₀ : WO S T → ℂ)
    (hf₀ : Vac ψ S T M M' (fun _ => True) f₀) (T' : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ))
    (hT : IsPlaceModel ψ (symplO S T) (heisO ψ S T) (∑ i, (L i).q.e) (latO S T (M : Set _) (M' : Set _) fun _ => True) 1 f₀ T') :
    ∃ Tm : SB (Matrix (L 0).Y (L 0).Y' (L 0).k) →ₗ[ℂ] (WO S T → ℂ),
      (ofSplit (L 0).q).IsModel ψ (L 0).FS (L 0).FT Tm ∧ Tm (L 0).Φ = T' (prodDat L) ∧
      ∃ T'' : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ),
        IsPlaceModel ψ (symplO S T) (heisO ψ S T) (∑ i : Fin n, (L i.succ).q.e) (latO S T (M : Set _) (M' : Set _) fun _ => True) 1 f₀ T'' ∧
        ∀ Φ₀ : SB (Matrix (L 0).Y (L 0).Y' (L 0).k),
          (Φ₀ : Matrix (L 0).Y (L 0).Y' (L 0).k → ℂ) = Set.indicator {x | (ofSplit (L 0).q).up (L 0).FS (L 0).FT x ∈
            latO S T (M : Set _) (M' : Set _) (· = (L 0).q.v)} (fun _ => 1) →
          Tm Φ₀ = T'' (prodDat fun i : Fin n => L i.succ) := by
  have horth := orth_sum L hinj
  have hsum : ∑ i, (L i).q.e = (∑ i : Fin n, (L i.succ).q.e) + (L 0).q.e := by
    rw [Fin.sum_univ_succ, add_comm]
  have hT2 := hT
  rw [hsum] at hT2
  have hθ : ∀ Φ', IsSBHalf ((∑ i : Fin n, (L i.succ).q.e) + (L 0).q.e) (latO S T (M : Set _) (M' : Set _) fun _ => True) Φ' →
      IsThetaFunO ψ S T (T' Φ') := by
    intro Φ' h
    rw [← hsum] at h
    exact GlobalTheory.T.isThetaFunO_splitPlaces_schrodingerModel_sum D ψ hψ S T M M' hM hM' (n+1) L hinj f₀ T' hf₀ hT Φ' h
  have hsbL := prodDat_isSBHalf hM hM' n (fun i => L i.succ) (hinj.comp (Fin.succ_injective n))
  have hsb : ∀ Ψ ∈ SB (Matrix (L 0).Y (L 0).Y' (L 0).k), IsSBHalf ((∑ i : Fin n, (L i.succ).q.e) + (L 0).q.e) (latO S T (M : Set _) (M' : Set _) fun _ => True)
      ((ofSplit (L 0).q).tensorAt (L 0).FS (L 0).FT (prodDat fun i : Fin n => L i.succ) Ψ) :=
    fun Ψ hΨ => GlobalTheory.T.schwartzBruhatHalf_tensor_split_place_selfDual D ψ S T M M' hM hM' (L 0) _ horth _ hsbL Ψ hΨ
  have hmodel := tensorL_isModel (ofSplit (L 0).q) ψ (L 0).FS (L 0).FT _ horth _
    (prodDat fun i : Fin n => L i.succ) hsbL.1 f₀ T' hT2 hθ hsb
  obtain ⟨T'', hT'', hT''eq⟩ := GlobalTheory.T.isPlaceModel_tensor_splitPlaceLatticeIndicator D ψ S T M M' hM hM' (L 0) _ horth f₀ T' hT2
  refine ⟨T' ∘ₗ (ofSplit (L 0).q).tensorL (L 0).FS (L 0).FT (prodDat fun i : Fin n => L i.succ), hmodel, ?_,
    T'', hT'', ?_⟩
  · rw [LinearMap.comp_apply, Place.tensorL_apply, prodDat_succ L hinj]
  · intro Φ₀ hΦ₀
    rw [LinearMap.comp_apply, Place.tensorL_apply, hΦ₀, hT''eq]
end GlobalTheory.VecProd
