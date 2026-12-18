-- Prove2me | solution 1 for GlobalTheory.LogMean.regLog_le_log_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:22.224309+00:00
-- url     : https://prove2.me/submissions/20cfd502-7478-4b64-8598-f21de349ed72

import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChartStatement
import Definitions.hex_0c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialRepresentationStatement
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerChartLogMeanBoundStatement
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_41.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricCutoffIntegrable
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b8.hex_ef.Thm_GlobalTheory_LieMet_IsLieMetric_of_anRead
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4c.hex_31.Thm_GlobalTheory_Mean4O_Setup_Core_exp_le_r
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_47.hex_9c.Thm_GlobalTheory_ShFam_IsDivNorm_of_anRead
import Theorems.hex_2a.hex_3f.Thm_GlobalTheory_ShFam_IsKaehlerForm_of_anRead
import Theorems.hex_5d.hex_0a.Thm_GlobalTheory_T_chart_potential_representation
import Theorems.hex_3b.hex_9c.Thm_GlobalTheory_T_kaehler_chart_log_mean_bound
import Theorems.hex_30.hex_2c.Thm_GlobalTheory_T_log_ball_bound_local_chart
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_ea.Thm_GlobalTheory_Weight_IsSmooth_of_anRead
import Theorems.hex_30.hex_7d.Thm_GlobalTheory_Weight_SemiPos_of_anRead
import Theorems.hex_d1.hex_c8.Thm_GlobalTheory_Weight_StrictPos_of_anRead
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogMean
namespace GlobalTheory.LogMean
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.HeightParts.KernelSt → GlobalTheory.HeightParts.OnCore fun _ O _ P =>
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ (c : O.s.Comp) (σ : _ →+* ℂ)
      (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (y : GlobalTheory.TrueGeo.Pts (O.var c) σ), y ∈ ch.e.source →
      Integrable (fun ξ => Real.log (O.met.r c σ (P.exph c σ ch y (t • ξ))) * GlobalTheory.ChernReg.cutoff (P.om c σ ch y ξ)) ∧
      rhoIn (P.om c σ) (P.exph c σ) (fun z => Real.log (O.met.r c σ z)) ch y t ≤ Real.log (C * Real.log (1 / t)) := by
  intro h2 hH hK D O x P hc hf hr
  have hcore : O.Core := ⟨x, P, hc⟩
  have key : ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ), ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (y : GlobalTheory.TrueGeo.Pts (O.var c) σ), y ∈ ch.e.source →
      Integrable (fun ξ => Real.log (O.met.r c σ (P.exph c σ ch y (t • ξ))) * GlobalTheory.ChernReg.cutoff (P.om c σ ch y ξ)) ∧
      rhoIn (P.om c σ) (P.exph c σ) (fun z => Real.log (O.met.r c σ z)) ch y t ≤ Real.log (C * Real.log (1 / t)) := by
    intro c σ
    refine GlobalTheory.T.kaehler_chart_log_mean_bound hK (P.om c σ) (P.exph c σ) (O.met.r c σ) ((P.om_kaehler c σ).of_anRead _) (P.exph_is c σ)
      (fun y => hcore.exp_le_r c σ y) fun y₀ => ?_
    obtain ⟨ch, U, Φ, H, I, hy, hU, hyU, hUt, hΦ, hbij, hHc, he⟩ := GlobalTheory.T.chart_potential_representation h2 hH D O x P hc hf hr c σ y₀
    exact ⟨ch, hy, GlobalTheory.T.log_ball_bound_local_chart U (ch.e y₀) Φ H _ I hU hyU hΦ hbij hHc
      (fun v => (Real.exp_pos 1).le.trans (hcore.exp_le_r c σ _)) he⟩
  choose C t₀ hC ht₀ hb using key
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : O.s.Comp × (D.what₂.LL →+* ℂ) => C q.1 q.2).bddAbove
  obtain ⟨N, hN⟩ := (Set.finite_range fun q : O.s.Comp × (D.what₂.LL →+* ℂ) => 1 / t₀ q.1 q.2).bddAbove
  refine ⟨max M 1, 1 / max N 2, by positivity, by positivity, fun t ht htt c σ ch y hy => ?_⟩
  have hN' : 1 / t₀ c σ ≤ max N 2 := (hN ⟨(c, σ), rfl⟩).trans (le_max_left _ _)
  have htc : t ≤ t₀ c σ := htt.trans ((one_div_le (ht₀ c σ) (by positivity)).1 hN')
  have ht1 : t < 1 := htt.trans_lt ((one_div_le_one_div_of_le two_pos (le_max_right N 2)).trans_lt (by norm_num))
  have hl : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht ht1)
  obtain ⟨h1, h2'⟩ := hb c σ t ht htc ch y hy
  exact ⟨h1, h2'.trans (Real.log_le_log (mul_pos (hC c σ) hl)
    (mul_le_mul_of_nonneg_right ((hM ⟨(c, σ), rfl⟩).trans (le_max_left _ _)) hl.le))⟩
end GlobalTheory.LogMean
