-- Prove2me | solution 1 for GlobalTheory.BotSmallTransl.heis_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:10.863296+00:00
-- url     : https://prove2.me/submissions/88626165-268f-4a74-88c8-0969473ee578

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_e5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslation
import Definitions.hex_cd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharIntegrable
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjIdealIndicatorUnitBlockTranslateReadsWeilOpe
import Theorems.hex_53.hex_35.Thm_GlobalTheory_BotSmallTransl_heis_off
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_60.hex_ba.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_dec
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c8.hex_02.Thm_Formalism_IndefR_Fin_Four_IsInv_congr
import Theorems.hex_e1.hex_cb.Thm_Formalism_IndefR_Fin_Four_IsSB_modul
import Theorems.hex_c5.hex_79.Thm_Formalism_IndefR_Fin_Four_IsSB_trans
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_bb.hex_a7.Thm_Formalism_IndefR_Fin_idemSum_mul_self
import Theorems.hex_4e.hex_00.Thm_Formalism_IndefR_Fin_symplO_add_right
import Theorems.hex_e1.hex_d7.Thm_Formalism_IndefR_Fin_symplO_zero_right
import Theorems.hex_2a.hex_95.Thm_Formalism_IndefR_Fock_DRho_infPart_cA
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f9.hex_4d.Thm_Formalism_NormUnitaryCountingLemmas_NU_sub_sub
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_9f.hex_4a.Thm_GlobalTheory_BotSmallDict_IsRootOne_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_85.hex_91.Thm_GlobalTheory_Core_Rk_TrueE_elim
import Theorems.hex_3a.hex_07.Thm_GlobalTheory_Core_Rk_TrueF_elim
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0e.hex_0e.Thm_GlobalTheory_FunObj_SqNum_IsMinPol_ne_zero
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_11.hex_78.Thm_GlobalTheory_LocReduction_fix_conj
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_LocReduction_fix_half
import Theorems.hex_60.hex_b1.Thm_GlobalTheory_LocReduction_heis_add
import Theorems.hex_82.hex_87.Thm_GlobalTheory_LocReduction_heis_comm
import Theorems.hex_8c.hex_00.Thm_GlobalTheory_LocReduction_heis_smul
import Theorems.hex_ab.hex_07.Thm_GlobalTheory_LocReduction_isHalf_smul
import Theorems.hex_e1.hex_ad.Thm_GlobalTheory_LocReduction_lattice_facts
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_0b.hex_89.Thm_GlobalTheory_NormExact_IsScale_ne_zero
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_95.hex_41.Thm_GlobalTheory_PlaceModel_heisL_heisL
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_PlaceModel_symplO_add_right
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_06.hex_74.Thm_GlobalTheory_PlaceVec_infPart_cA
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_1b.hex_37.Thm_GlobalTheory_RowClaim_FormulaAt_ne_zero
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_Square_Sq_Twisted_ne_zero
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_VacuumScalar_lattice_facts
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.BotSmallTransl
open GlobalTheory.PlaceModel GlobalTheory.LocReduction Formalism.IndefR.Fin.LevelGroupLemmas.Lat
open scoped TensorProduct
variable {D : D7}
variable {S T : HSp D} {LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {LT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {ψ : AddChar (AF D.host.F) ℂ}
set_option maxHeartbeats 1600000
namespace GlobalTheory.BotSmallTransl
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S LS) (hT : IsSelfDualC T LT) {e : Formalism.L2.Theta.AE D}
    {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P) {vac : WO S T → ℂ} (hv : IsThetaFunO ψ S T vac)
    {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) (cA D e) (latO S T LS LT fun _ => True) 1 vac Tm)
    {w : WO S T} (hw : w ∈ latO S T LS LT fun _ => True) {c : ℂ} (hc : c ≠ 0) (hu : heisO ψ S T w vac = c • vac)
    {Φ : WO S T → ℂ} (hΦ : IsSBHalf (cA D e) (latO S T LS LT fun _ => True) Φ)
    (hsupp : ∀ t, Φ t ≠ 0 → t ∈ latO S T LS LT fun _ => True) :
    heisO ψ S T w (Tm Φ) = c • Tm fun t => Φ (t + cA D e • w) := by
  have hee := GlobalTheory.PlaceVec.idemSum_mul_self he
  have hcc : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, hee]
  have hec := he.2
  have hinf := GlobalTheory.PlaceVec.infPart_cA (GlobalTheory.PlaceVec.idemSum_infPart he)
  have hLL := (lattice_facts (S := S) (T := T) hψ hS hT hcc hinf).1
  have hb : cA D (cA D e) = e := GlobalTheory.DualPairCheck.cA_cA e
  have hfix : ∀ u ∈ latO S T LS LT fun _ => True, (IsHalf e u ∨ IsHalf (cA D e) u) → heisO ψ S T u vac = vac :=
    fun u hu h => h.elim (fun h => fix_conj hLL hTm hu (by rwa [hb])) fun h => fix_half hTm hu h
  have hA : IsHalf (cA D e) (cA D e • w) := isHalf_smul.2 (by rw [smul_smul, hcc])
  have hB : IsHalf e (e • w) := isHalf_smul.2 (by rw [smul_smul, hee])
  have hAL := GlobalTheory.PlaceModelSum.idem_smul_latO hcc hw
  have hBL := GlobalTheory.PlaceModelSum.idem_smul_latO hee hw
  have k : cA D (1 - cA D e - e) = 1 - e - cA D e := by rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_one, hb]
  have h1 : ∀ x : WO S T, IsHalf (cA D e) x → symplO S T ((1 - cA D e - e) • w) x = 0 := fun x hx => by
    have : (1 - e - cA D e) * cA D e = 0 := by linear_combination -hec - hcc
    rw [← isHalf_smul.1 hx, symplO_smul, k, smul_smul, this, zero_smul, symplO_zero_right]
  have h2 : ∀ x : WO S T, IsHalf e x → symplO S T ((1 - cA D e - e) • w) x = 0 := fun x hx => by
    have : (1 - e - cA D e) * e = 0 := by linear_combination -hec - hee
    rw [← isHalf_smul.1 hx, symplO_smul, k, smul_smul, this, zero_smul, symplO_zero_right]
  have hp : ψ (symplOH S T (cA D e • w) (e • w)) ≠ 0 := (AddChar.val_isUnit ψ _).ne_zero
  have dec : ∀ f, ψ (symplOH S T (cA D e • w) (e • w)) • heisO ψ S T w f =
      heisO ψ S T ((1 - cA D e - e) • w) (heisO ψ S T (cA D e • w) (heisO ψ S T (e • w) f)) := fun f => by
    have e1 : w = (1 - cA D e - e) • w + (cA D e • w + e • w) := by
      rw [← add_smul, ← add_smul, sub_sub, sub_add_cancel, one_smul]
    have e2 : heisO ψ S T (cA D e • w) (heisO ψ S T (e • w) f) =
        ψ (symplOH S T (cA D e • w) (e • w)) • heisO ψ S T (cA D e • w + e • w) f := heisL_heisL S T ψ _ _ f
    rw [e2, heis_smul, ← heis_add (by rw [symplO_add_right, h1 _ hA, h2 _ hB, add_zero]), ← e1]
  have hvu := dec vac
  rw [hfix _ hBL (Or.inl hB), hfix _ hAL (Or.inr hA), hu, smul_smul] at hvu
  have hoff := heis_off hψ hS hT he hv hTm hfix h1 (by rwa [hb]) (mul_ne_zero hp hc) hvu.symm hΦ
  have hm : heisO ψ S T (e • w) (Tm Φ) = Tm Φ := by
    rw [← hTm.modul Φ hΦ _ (by rwa [hb])]
    congr 1
    funext t
    by_cases ht : Φ t = 0
    · rw [ht, mul_zero]
    · rw [hLL t (hsupp t ht) (hΦ.1 t ht) _ hBL (by rwa [hb]), one_mul]
  have hF := dec (Tm Φ)
  rw [hm, heis_comm, h1 _ hA, AddChar.map_zero_eq_one, one_smul, hoff, heis_smul, ← hTm.trans Φ hΦ _ hA, mul_smul] at hF
  exact smul_right_injective _ hp hF
end GlobalTheory.BotSmallTransl
