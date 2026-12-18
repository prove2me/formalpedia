-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Lev6.index_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:08:04.569783+00:00
-- url     : https://prove2.me/submissions/06e6410e-6a0a-454c-9345-83d6b5aff2a8

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_62.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsCompactSub
import Theorems.hex_87.hex_0a.Thm_PositivityTheory_Rg_BcB_F_Lev6_fp_ind
import Theorems.hex_13.hex_ff.Thm_PositivityTheory_Rg_BcB_F_Lev6_hint_ind_le
import Theorems.hex_e6.hex_fd.Thm_PositivityTheory_Rg_BcB_F_Lev6_hcs_ind
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ee.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x5_relIndex_ne_zero
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_BCT_StTw2Add_isOpen_isCompact_KK
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CompanionTheory_IwLevels_relIndex_ne_zero
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_StepBound_sq_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Mem_Col2_LevOk_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_b4.hex_bc.Thm_GlobalTheory_RootEx_Supp_Bd_mono
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_c5.hex_53.Thm_GlobalTheory_UnitLemma_StabIndex_relIndex_ne_zero
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_c4.hex_3e.Thm_PositivityTheory_Rg_BcB_F_FinConv_isCompact_maximal_pair
import Theorems.hex_88.hex_c8.Thm_PositivityTheory_Rg_BcB_F_FinConv_isOpen_levelSub
import Theorems.hex_2a.hex_12.Thm_PositivityTheory_Rg_BcB_F_FinConv_mem_levelSub
import Theorems.hex_6a.hex_21.Thm_PositivityTheory_Rg_BcB_F_Hint_ind_mul
import Theorems.hex_84.hex_b2.Thm_PositivityTheory_Rg_BcB_F_Hint_relIndex_ne_zero
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Lev6
open FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {S : Set (Pl E)}
variable (hmul : ∀ (i : Slot S) (x y : Gf E a b), i.cp a b (x * y) = i.cp a b x * i.cp a b y)
namespace PositivityTheory.Rg.BcB.F.Lev6
theorem _root_.solution (h2 : HintProd) (hcont : ∀ i : Slot S, Continuous (i.cp a b))
    (hinj : ∀ x y : Gf E a b, (∀ i : Slot S, i.cp a b x = i.cp a b y) → x = y)
    (hsurj : ∀ y : ∀ i : Slot S, GLw a i.pl × GLw b i.pl, (∀ᶠ i in cofinite, y i ∈ K2 a b i.pl) →
      ∃ x, ∀ i : Slot S, i.cp a b x = y i)
    (hev : ∀ x : Gf E a b, ∀ᶠ i : Slot S in cofinite, i.cp a b x ∈ K2 a b i.pl)
    (hK : ∀ x, x ∈ (Kf E a).prod (Kf E b) ↔ ∀ i : Slot S, i.cp a b x ∈ K2 a b i.pl)
    (L : ∀ i : Slot S, Subgroup (GLw a i.pl × GLw b i.pl))
    (hL : ∀ i, IsOpen (L i : Set (GLw a i.pl × GLw b i.pl)) ∧ L i ≤ K2 a b i.pl)
    (hLe : ∀ᶠ i in cofinite, L i = K2 a b i.pl) :
    (((levelSub hmul L).relIndex ((Kf E a).prod (Kf E b)) : ℕ) : ℂ) =
      ∏ᶠ i, (((L i).relIndex (K2 a b i.pl) : ℕ) : ℂ) := by
  have hle : levelSub hmul L ≤ (Kf E a).prod (Kf E b) := fun x hx =>
    (hK x).2 fun i => (hL i).2 ((mem_levelSub hmul L x).1 hx i)
  have hidx : (levelSub hmul L).relIndex ((Kf E a).prod (Kf E b)) ≠ 0 :=
    Hint.relIndex_ne_zero (isOpen_levelSub hmul hcont hK L hL hLe) isCompact_maximal_pair
  have hp := h2 (Slot S) (Gf E a b) (fun i => GLw a i.pl × GLw b i.pl) (pc hmul) ((Kf E a).prod (Kf E b))
    (fun i => K2 a b i.pl) L (fun i => (L i : Set (GLw a i.pl × GLw b i.pl)).indicator (1 : GLw a i.pl × GLw b i.pl → ℂ)) hinj hsurj hev hK
    (fun i => ⟨(GlobalTheory.BCT.StTw2Add.isOpen_isCompact_KK a b i.pl).2, (GlobalTheory.BCT.StTw2Add.isOpen_isCompact_KK a b i.pl).1,
      (hL i).1, hcs_ind ((L i).isClosed_of_isOpen (hL i).1) (GlobalTheory.BCT.StTw2Add.isOpen_isCompact_KK a b i.pl).2
        (fun _ hx => (hL i).2 hx),
      fun u hu x => Hint.ind_mul (L i) hu x⟩)
    (hLe.mono fun i hi => by
      show (L i : Set (GLw a i.pl × GLw b i.pl)).indicator (1 : GLw a i.pl × GLw b i.pl → ℂ) =
        (K2 a b i.pl : Set (GLw a i.pl × GLw b i.pl)).indicator 1
      rw [hi])
  have e1 : (fun x => ∏ᶠ i, (L i : Set (GLw a i.pl × GLw b i.pl)).indicator (1 : GLw a i.pl × GLw b i.pl → ℂ) (pc hmul i x)) =
      ((levelSub hmul L : Subgroup (Gf E a b)) : Set (Gf E a b)).indicator (1 : Gf E a b → ℂ) := by
    funext x
    have := fp_ind hmul hev L (fun _ => 1) (hLe.mono fun i hi => ⟨hi, rfl⟩) x
    rw [finprod_one] at this
    by_cases hx : x ∈ levelSub hmul L
    · rw [if_pos hx] at this
      rw [Set.indicator_of_mem (show x ∈ ((levelSub hmul L : Subgroup (Gf E a b)) : Set (Gf E a b)) from hx)]
      exact this
    · rw [if_neg hx] at this
      rw [Set.indicator_of_notMem (show x ∉ ((levelSub hmul L : Subgroup (Gf E a b)) : Set (Gf E a b)) from hx)]
      exact this
  have hp' : hint ((Kf E a).prod (Kf E b)) (((levelSub hmul L : Subgroup (Gf E a b)) : Set (Gf E a b)).indicator 1) =
      ∏ᶠ i, hint (K2 a b i.pl) ((L i : Set (GLw a i.pl × GLw b i.pl)).indicator 1) := by
    rw [← e1]; exact hp
  have e2 : ∀ i : Slot S, hint (K2 a b i.pl) ((L i : Set (GLw a i.pl × GLw b i.pl)).indicator 1) =
      (((L i).relIndex (K2 a b i.pl) : ℕ) : ℂ)⁻¹ := fun i =>
    hint_ind_le _ _ (hL i).2 (Hint.relIndex_ne_zero (hL i).1 (GlobalTheory.BCT.StTw2Add.isOpen_isCompact_KK a b i.pl).2)
  rw [hint_ind_le _ _ hle hidx, finprod_congr e2, finprod_inv_distrib] at hp'
  exact inv_inj.1 hp'
end PositivityTheory.Rg.BcB.F.Lev6
