-- Prove2me | solution 1 for UpperTheory.Dv.Thin.core_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:39:37.37332+00:00
-- url     : https://prove2.me/submissions/6d06b642-d701-400b-a7fa-384457dfb12b

import Mathlib
import Definitions.hex_8d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPhiHatIndPhi
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRulesExistAndCusp
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGeneratorPointwiseBoundOrthonormalFrame
import Definitions.hex_a9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IntegralityBoundOfFamilyContainingScaledThetaRul
import Definitions.hex_c0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBlockProductMemIntegralHarmonic
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsNabUncond
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Definitions.hex_26.hex_b0.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ThinCore
import Theorems.hex_7f.hex_98.Thm_UpperTheory_Dv_Thin_theta_sup_le
import Theorems.hex_d7.hex_f9.Thm_UpperTheory_Dv_Thin_theta_lower
import Theorems.hex_35.hex_aa.Thm_UpperTheory_Dv_Thin_thetaDegreeConst_le_three_mul_cube
import Theorems.hex_ba.hex_df.Thm_UpperTheory_Dv_Thin_cc_le
import Theorems.hex_20.hex_52.Thm_UpperTheory_Dv_Thin_loss_le
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_c8.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_0f.hex_29.Thm_Formalism_L2_PjFree_cusp_ofPj
import Theorems.hex_08.hex_3a.Thm_Formalism_L2_PjFree_goodEmb_iff
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7c.hex_89.Thm_Formalism_L2_Pj_hostSize_f
import Theorems.hex_23.hex_6a.Thm_Formalism_L2_Pj_hostSize_rd
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_26.hex_76.Thm_Formalism_MainNotions_StandardLattice_finrank_host
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_b0.hex_6a.Thm_GlobalTheory_AllWt_cuspW_wtZ
import Theorems.hex_38.hex_03.Thm_GlobalTheory_AllWt_modelWt_wtZ
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_ad.hex_ce.Thm_GlobalTheory_BlockProdEx_exists_blockProd_mem_harmA
import Theorems.hex_1c.hex_9a.Thm_GlobalTheory_CanonConn_exists_isNab_uncond
import Theorems.hex_d2.hex_79.Thm_GlobalTheory_CovTop_Deep_Good_rd
import Theorems.hex_2e.hex_71.Thm_GlobalTheory_Dict_thInCusp_cusp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_f5.Thm_GlobalTheory_MemLoc_TPhi_log_pow
import Theorems.hex_cf.hex_91.Thm_GlobalTheory_PinNum_finrank_host
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_StabOrder_finrank_host
import Theorems.hex_47.hex_c8.Thm_GlobalTheory_SupDict_finrank_host
import Theorems.hex_49.hex_6b.Thm_GlobalTheory_SupDict_one_le_dE
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_3f.hex_d6.Thm_GlobalTheory_WtSizes_one_le_dE
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_thetaRule_exists_and_eval
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2e.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hcol
import Theorems.hex_0c.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_la1_pos_of_mem_dom
import Theorems.hex_9b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_minimumSq_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.RawThetaSup GlobalTheory.BlockTh
noncomputable section
open UpperTheory UpperTheory.Dv UpperTheory.Dv.Thin
variable {D : D7} {j : ℕ} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r}
  {dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r}
set_option maxHeartbeats 1000000
namespace UpperTheory.Dv.Thin
theorem _root_.solution (hLw : Laws D j Xo c U dict) (α : 𝓞 D.host.E) (hα : α * H.bar α = (l.M : 𝓞 D.host.E))
    (hMb : l.Mb = Ideal.span {H.bar α}) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hDom : Dom a n) (hLP : LastPos Dw a)
    {b : ℝ} (hb : 1000 ≤ b) (hrn : D.R.r ≤ n) (hcol : D.R.f * D.R.r * (D.R.r + 1) ≤ 2 * n)
    (hfrn : (D.R.f : ℝ) * D.R.r * n ≤ b) (hrd : D.host.rdE ^ 7 ≤ b) (hM1 : b ^ 16 ≤ l.M) (hM2 : (l.M : ℝ) ≤ b ^ 70)
    (hDF : ((Formalism.L2.Pj.DF Dw a : ℕ) : ℝ) ≤ b ^ 2) {R0 : ℝ}
    (hrun : GlobalTheory.EtaAn.RunOK D.host.E D.R.r (Formalism.L2.Pj.DF Dw a) l.M R0 D.R.m) (hm : Dw.q ≤ D.R.m)
    {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) (k : (U σ).Comp) (x : Frame ((U σ).X k).Ψ D.R.r) (hx : x ∈ ((U σ).X k).dom)
    (hs : (l.M : ℝ) * ((U σ).X k).firstMinimumSq x ≤ 1) :
    ∃ f ∈ cuspW Xo c U (wtZ a n), rdU (U σ) f k x ≠ 0 ∧ ∀ z : FPt (U σ).X,
      Real.exp (-(2 * (I2.PT.f D.host.E : ℝ) / (I2.PT.rd D.host.E ^ 2 * ((U σ).X k).la1 x ^ 2) / 1250)) *
        ptN (modelWt (U σ) (wtZ a n)) (rdU (U σ) f) ⟨z.1, z.2.1⟩ ≤ ptN (modelWt (U σ) (wtZ a n)) (rdU (U σ) f) ⟨k, x⟩ := by
  have hci := GlobalTheory.chartIndependence_unconditional
  obtain ⟨st, nab, hnab⟩ := GlobalTheory.CanonConn.exists_isNab_uncond D.host.E H Dw l Xo c
  have hpq : D.R.r = Dw.p + Dw.q := (hLw.unf σ hσ).1
  have ef := hostSize_f D
  have hf1 : 1 ≤ D.R.f := by
    have := GlobalTheory.SupDict.finrank_host D
    have := Module.finrank_pos (R := ℚ) (M := D.host.E)
    omega
  have hr1 : 1 ≤ D.R.r ∧ D.R.m ≤ D.R.r := by
    have := D.R.m_add_three_le_k
    unfold Formalism.BasicNotions.Ranks.r
    omega
  obtain ⟨P, hP, hB, hdeg, hl1⟩ := GlobalTheory.BlockProdEx.exists_blockProd_mem_harmA D.host.E H Dw l c a n hDom.1
    (by rw [ef, ← hpq]; exact hcol)
  choose g hg hgs using fun q : Fin n → LevQ Dw l =>
    (GlobalTheory.thetaRule_exists_and_eval hci D.host.E H Dw l Xo c nab hnab a n (fun i => levRep (q i)) P hP).1
  have hcusp : ∀ q, g q ∈ cuspW Xo c U (wtZ a n) := fun q => by
    rw [cuspW_wtZ, ← Formalism.L2.PjFree.cusp_ofPj]
    exact GlobalTheory.Dict.thInCusp_cusp hci D.host.E H Dw l Xo c D.R.r (fun σ => Formalism.L2.PjFree.Unf.ofPj (U σ)) hr1.1
      (fun σ hσ => (Formalism.L2.PjFree.isUnf_ofPj _).2 (hLw.unf σ ((Formalism.L2.PjFree.goodEmb_iff σ).1 hσ))) nab hnab a n hDom hLP
      _ ⟨_, _, hP, hg q⟩
  have hfR : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf1
  have hrR : (1 : ℝ) ≤ D.R.r := by exact_mod_cast hr1.1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hr1.1.trans hrn
  have hmR : (D.R.m : ℝ) ≤ D.R.r := by exact_mod_cast hr1.2
  have hb1 : 1 ≤ b := by linarith
  have hfr : (D.R.f : ℝ) * D.R.r ≤ b := (le_mul_of_one_le_right (by positivity) hnR).trans hfrn
  have hrb : (D.R.r : ℝ) ≤ b := (le_mul_of_one_le_left (by positivity) hfR).trans hfr
  have hnb : (n : ℝ) ≤ b := (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hfR hrR)).trans hfrn
  have hd : (I2.dstar (E := D.host.E) D.R.m : ℝ) ≤ 2 * b := by
    have e : (I2.dstar (E := D.host.E) D.R.m : ℝ) = 2 * ((I2.PT.f D.host.E : ℝ) * D.R.m) := by
      unfold I2.dstar; push_cast; ring
    rw [e, ef]
    have : (D.R.f : ℝ) * D.R.m ≤ D.R.f * D.R.r := by gcongr
    linarith
  have hrd1 : 1 ≤ D.host.rdE :=
    show 1 ≤ rdE D.host.E from Real.one_le_rpow (GlobalTheory.SupDict.one_le_dE D.host.E) (by positivity)
  have hrdb : D.host.rdE ≤ b := (le_self_pow₀ hrd1 (by norm_num)).trans hrd
  have hRR : I2.RR (E := D.host.E) = D.host.rdE ^ 7 := by unfold I2.RR; rw [hostSize_rd]
  obtain ⟨q, hq⟩ := theta_lower hLw hσ hDom hnab α hα hMb hP hB hdeg hg hgs hrun hm
    (thetaDegreeConst_le_three_mul_cube D.host.E D.R.r n D.R.m hb hrb hnb hd)
    (cc_le hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rw [hRR]; positivity) hnb (hmR.trans hrb) hd
      (hRR ▸ hrd) hM1) k x hx
  have hlb1 : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlb : Real.log b ≤ b := Real.log_le_self (by linarith)
  have hM0 : (1 : ℝ) ≤ l.M := (one_le_pow₀ hb1).trans hM1
  have hlM : Real.log l.M ≤ 70 * Real.log b := by
    have := Real.log_le_log (by linarith) hM2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hρ : ∑ m ∈ P.support, ‖σ (P.coeff m)‖ ≤ Real.exp ((Formalism.L2.Pj.DF Dw a : ℕ) * b) := by
    refine (hl1 σ).trans ?_
    rw [Real.exp_nat_mul, ← hpq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp b]) _
  have hla := ReciprocityTheory.ChartRestriction.G.AR.Inst.la1_pos_of_mem_dom ((U σ).X k) hr1.1 hx
  have hsq : ((U σ).X k).la1 x ^ 2 = ((U σ).X k).firstMinimumSq x := Real.sq_sqrt (MinimumGrowthBounds.minimumSq_nonneg _ hx)
  have hφ : b ^ 14 ≤ 2 * (I2.PT.f D.host.E : ℝ) / (I2.PT.rd D.host.E ^ 2 * ((U σ).X k).la1 x ^ 2) := by
    rw [← hsq] at hs
    rw [hostSize_rd, ef, le_div_iff₀ (by positivity)]
    calc b ^ 14 * (D.host.rdE ^ 2 * ((U σ).X k).la1 x ^ 2) ≤ b ^ 14 * (b ^ 2 * ((U σ).X k).la1 x ^ 2) := by gcongr
      _ = b ^ 16 * ((U σ).X k).la1 x ^ 2 := by ring
      _ ≤ l.M * ((U σ).X k).la1 x ^ 2 := by gcongr
      _ ≤ _ := by linarith
  have hloss := loss_le (N := (D.R.f * D.R.r * n : ℕ)) (lM := Real.log l.M) (z := (D.R.f : ℝ) * D.R.r * (3 * Real.log b))
    hb hφ (Nat.cast_nonneg _) hDF (Nat.cast_nonneg _) (by push_cast; exact hfrn) (Real.log_nonneg hM0) (by linarith)
    (by positivity) (by gcongr)
  rw [modelWt_wtZ]
  refine ⟨g q, hcusp q, fun h0 => ?_, fun z => ?_⟩
  · have e : ptN (laU (U σ) a n) (rdU (U σ) (g q)) ⟨k, x⟩ = 0 := by
      unfold ptN Data.pnorm
      rw [h0, norm_zero, zero_mul]
    rw [e, mul_zero] at hq
    exact absurd hq (not_le.2 (Real.exp_pos _))
  · have hz := theta_sup_le hLw hσ hDom hnab hP (hg q) (hcusp q) (L := 3 * Real.log b) (κ := b ^ 2) (by linarith) hrn
      (by linarith) ((Real.log_le_log (show 0 < D.host.rdE by linarith) hrdb).trans (by linarith))
      ((Real.log_le_log (by positivity) hfr).trans (by linarith)) hDF (by nlinarith)
      (by rw [Real.log_pow]; push_cast; linarith) hρ z
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-(((Formalism.L2.Pj.DF Dw a : ℕ) : ℝ) / 2) * Real.log (Real.pi * (2 * xiR D))))
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans (le_trans ?_ hq)
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
end UpperTheory.Dv.Thin
