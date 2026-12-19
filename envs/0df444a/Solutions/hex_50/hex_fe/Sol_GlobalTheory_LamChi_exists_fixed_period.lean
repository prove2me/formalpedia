-- Prove2me | solution 1 for GlobalTheory.LamChi.exists_fixed_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:02:33.132481+00:00
-- url     : https://prove2.me/submissions/66e8fd4e-e6eb-48e8-975c-453077c50c13

import Mathlib
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRestrict
import Definitions.hex_f4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTower
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeight
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_19.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInertiaFixedNearAlmostFixedCoefficientsStatement
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyPolyOfStable
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_0a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_VF_l_ne_zero
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d1.hex_d1.Thm_Formalism_L2_Th1_C_USideA_l_ne_zero
import Theorems.hex_21.hex_6b.Thm_Formalism_L2_Th1_C_USideB_l_ne_zero
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_3a.hex_a5.Thm_Formalism_MainNotions_LatticeVariant_l_ne_zero
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c8.hex_1b.Thm_GlobalTheory_BKIntegralToRational_l_ne_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_LamPr_l_ne_zero
import Theorems.hex_50.hex_76.Thm_GlobalTheory_LamPr_norm_l_lt_one
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_52.hex_33.Thm_GlobalTheory_ResSel_SmallSub_l_ne_zero
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_SelDetLength_l_ne_zero
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_63.hex_1c.Thm_GlobalTheory_ToricFactor_l_ne_zero
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_33.hex_12.Thm_GlobalTheory_TwistDet_l_ne_zero
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois
open scoped TensorProduct MatrixGroups Matrix
open GlobalTheory.LambdaValuationPowers
open GlobalTheory GlobalTheory.LamChi
open GlobalTheory.LamPr
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LamChi
theorem _root_.solution (c : Coef l) (y : ℂ_[l]) (hy : y ≠ 0)
    (h : ∀ δ : ℝ, 0 < δ → ∃ z : Qbar l, FixIc c z ∧ ‖(z : ℂ_[l]) - y‖ ≤ δ) :
    ∃ (a : Qbar l) (u : ℂ_[l]) (p : ℕ → Qbar l), y = u * a ∧ ‖u‖ = 1 ∧
      ∀ n, ‖p n‖ = 1 ∧ FixIc c (p n) ∧ ‖(p n : ℂ_[l]) - u‖ ≤ ‖((l : ℕ) : Qbar l) ^ n‖ := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hp : ∀ n : ℕ, 0 < ‖((l : ℕ) : Qbar l) ^ (n + 1)‖ := fun n => norm_pos_iff.2 (pow_ne_zero _ l_ne_zero)
  have h1 : ∀ n : ℕ, ‖((l : ℕ) : Qbar l) ^ (n + 1)‖ < 1 := fun n => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) norm_l_lt_one (by omega)
  choose z hz hzy using fun n : ℕ => h _ (mul_pos (hp n) hy0)
  have hn : ∀ n, ‖(z n : ℂ_[l])‖ = ‖y‖ := fun n => by
    have hlt : ‖(z n : ℂ_[l]) - y‖ < ‖y‖ := (hzy n).trans_lt (mul_lt_of_lt_one_left hy0 (h1 n))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (z n : ℂ_[l]) - y) (y := y) hlt.ne
    rwa [sub_add_cancel, max_eq_right hlt.le] at this
  have h0 : (z 0 : ℂ_[l]) ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact hy0.ne'
  have hd : ∀ n, ((z n / z 0 : Qbar l) : ℂ_[l]) = (z n : ℂ_[l]) / z 0 := fun n =>
    map_div₀ (algebraMap (Qbar l) ℂ_[l]) _ _
  refine ⟨z 0, y / z 0, fun n => z n / z 0, by field_simp, by rw [norm_div, hn, div_self hy0.ne'], fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [← PadicComplex.norm_extends, hd, norm_div, hn, hn, div_self hy0.ne']
  · intro τ ha hb
    rw [map_div₀, hz n τ ha hb, hz 0 τ ha hb]
  · rw [hd, ← sub_div, norm_div, hn, div_le_iff₀ hy0]
    refine (hzy n).trans (mul_le_mul_of_nonneg_right ?_ hy0.le)
    rw [norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) norm_l_lt_one.le (by omega)
end GlobalTheory.LamChi
