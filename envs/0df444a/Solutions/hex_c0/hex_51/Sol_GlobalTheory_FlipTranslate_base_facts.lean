-- Prove2me | solution 1 for GlobalTheory.FlipTranslate.base_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:47.26073+00:00
-- url     : https://prove2.me/submissions/87a6685a-854f-4c66-b388-5b8bf5257eae

import Mathlib
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFrMulInv
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorThreeStepsConjugatePlaces
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorEqUnitSmulCentralTranslatePlacePart
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffFrameMatrixIntegralOnH
import Definitions.hex_18.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedPairLatticeIffAdjointFrameMatrixInte
import Definitions.hex_a6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeIffUniformiserReductionVanishes
import Definitions.hex_2a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarDilationElementSupportDetPullback
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOFixOfIsThetaAt
import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_4d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumLiftDatumSameHalfTranslateConjugatePlac
import Theorems.hex_65.hex_34.Thm_GlobalTheory_FlipTranslate_isSBHalf_flatDat
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ff.hex_23.Thm_Formalism_FourierDecayAlt_P_S3x8_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_66.hex_b7.Thm_Formalism_IndefR_Fin_placeLatDual
import Theorems.hex_6d.hex_a8.Thm_Formalism_IndefR_Fin_placeModelAt_of
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_02.hex_8c.Thm_GlobalTheory_BigOn_Exp_AtTw_imp
import Theorems.hex_8a.hex_35.Thm_GlobalTheory_DilScalar_int_mul
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_65.hex_a2.Thm_GlobalTheory_ExportSeries_Model_ct_mul
import Theorems.hex_67.hex_c3.Thm_GlobalTheory_ExportSeries_Model_int_ct
import Theorems.hex_e2.hex_d6.Thm_GlobalTheory_ExportSeries_Model_int_mul
import Theorems.hex_00.hex_52.Thm_GlobalTheory_ExportSeries_SpecGood_idemAt_mul_idem
import Theorems.hex_d4.hex_20.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemSum
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_ExportSeries_SplitSet_mul_conj
import Theorems.hex_02.hex_3a.Thm_GlobalTheory_ExportSeries_idem_eq
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_3d.hex_08.Thm_GlobalTheory_FlatThreeSteps_idemAt_mul_idem
import Theorems.hex_66.hex_db.Thm_GlobalTheory_FrameRed_int_mul
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_4d.hex_1f.Thm_GlobalTheory_GeoActCompare_TameConj_cA_cA
import Theorems.hex_db.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CoefficientSpaceWeights_LFTie_weil
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_50.hex_5e.Thm_GlobalTheory_LiftFlatModel_cA_cA
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_63.hex_9b.Thm_GlobalTheory_Mem_UnipCocompact_idem_eq
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_43.hex_28.Thm_GlobalTheory_OnCmp_kerDat_tuple
import Theorems.hex_8f.hex_24.Thm_GlobalTheory_PartFlat_idem_mul_of_subset
import Theorems.hex_a2.hex_6f.Thm_GlobalTheory_PartFlat_isHalf_mono
import Theorems.hex_bc.hex_36.Thm_GlobalTheory_PartFlat_splitSet_tuple
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ae.hex_7a.Thm_GlobalTheory_SmoothAutCheck_mul_conj
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_SplitDualLat_cA_cA
import Theorems.hex_82.hex_d2.Thm_GlobalTheory_SplitLinear_isHalf_mono
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_SplitOnto_cA_cA
import Theorems.hex_70.hex_25.Thm_GlobalTheory_T_tameKernel_typePlaceThetaVector_latticeFixed
import Theorems.hex_08.hex_d5.Thm_GlobalTheory_TwistDetStab_idemAt_mul_idem
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory.BigOn.Exp.TupLe.Swap
open GlobalTheory GlobalTheory.FlipTranslate
open GlobalTheory.BaseCmp GlobalTheory.OnCmp Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas GlobalTheory.PartFlat
open GlobalTheory.ExportSeries.Model (ct int_mul int_ct ct_mul)
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.FlipTranslate
theorem _root_.solution (hC : GlobalTheory.Hk3.Core R F) (hG : QGuard R) {i : Fin D.R.m} {t : T0} (hV : VStd D i)
    {K L : Finset (Pl D.host.E)} (hK : K ⊆ R.Q t) (hL : L ⊆ R.Q t) (hd : Disjoint K L) {eg ea et : AE D}
    {fg b : WO (Vc D i) (Wc D i) → ℂ} (heg : IsIdemSum eg R.Pg) (hea : IsIdemSum ea K) (het : IsIdemSum et L)
    (hfg : IsTypeVec R i eg fg) (hb : ThAt R i ea fg (flatDat R i K (R.xiR t) ea) b) :
    IsThetaFunO R.ψ (Vc D i) (Wc D i) b ∧ ∀ u ∈ latAll (Vc D i) (Wc D i) (R.ΛV i) (R.ΛW i), (IsHalf et u ∨ IsHalf (cA D et) u) →
      heisO R.ψ (Vc D i) (Wc D i) u b = b := by
  have hk := kerDat_tuple (i := i) hC.lev hC.thP t
  have hsp := splitSet_tuple hC i t
  obtain ⟨hSV, hSW, hθ, hfix0⟩ := GlobalTheory.T.tameKernel_typePlaceThetaVector_latticeFixed D G Pl0 T0 A Ks R F hC hG i hV _ _ _ _ _ _ hk ⟨t, subset_rfl⟩ eg
    (idem (R.Q t)) fg heg hsp.isIdemSum hfg
  have hfix : ∀ {e : AE D} {P : Finset (Pl D.host.E)}, P ⊆ R.Q t → IsIdemSum e P →
      ∀ u ∈ latAll (Vc D i) (Wc D i) (R.ΛV i) (R.ΛW i), (IsHalf e u ∨ IsHalf (cA D e) u) →
      heisO R.ψ (Vc D i) (Wc D i) u fg = fg := fun {e P} hP he u hu h => by
    have hsub : idem (R.Q t) * e = e := by rw [← idem_eq he]; exact idem_mul_of_subset hsp hP
    have hsubc : cA D (idem (R.Q t)) * cA D e = cA D e := by rw [← map_mul, hsub]
    exact hfix0 u hu (h.imp (isHalf_mono hsub) (isHalf_mono hsubc))
  obtain ⟨Tm, hTm, -, hth, hfx⟩ := Formalism.IndefR.Fin.placeModelAt_of (Formalism.IndefR.Fin.placeLatDual D) R.ψ hk.weil.std _ _ _ _ hSV hSW
    K ea hea fg hθ (hfix hK hea) ea (Or.inl rfl)
  have hsb := isSBHalf_flatDat hC i hea (R.xiR t)
  rw [hb.2 Tm hTm]
  refine ⟨hth _ hsb, fun u hu h => hfx _ hsb u ?_ (hfix hL het u hu h)⟩
  have h1 : ea * et = 0 := by
    rw [← idem_eq hea, ← idem_eq het, show idem K = ∑ PP ∈ K, idemAt PP from rfl, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j hj => GlobalTheory.FlatThreeSteps.idemAt_mul_idem hsp hL (hK hj) (Finset.disjoint_left.1 hd hj)
  have h2 : ea * cA D et = 0 := by
    rw [← idem_eq hea, ← idem_eq het, idem, idem, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun c hc => hsp.mul_conj (hK ha) (hL hc)
  have h3 : cA D ea * cA D et = 0 := by rw [← map_mul, h1, map_zero]
  have h4 : cA D ea * et = 0 := by rw [← Formalism.L2.Theta.cA_cA et, ← map_mul, h2, map_zero]
  intro a c
  rcases h with h | h
  · rw [← h a c, ← mul_assoc, add_mul, h1, h4, add_zero, zero_mul]
  · rw [← h a c, ← mul_assoc, add_mul, h2, h3, add_zero, zero_mul]
end GlobalTheory.FlipTranslate
