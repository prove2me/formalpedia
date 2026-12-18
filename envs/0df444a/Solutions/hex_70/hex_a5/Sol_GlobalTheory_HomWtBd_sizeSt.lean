-- Prove2me | solution 1 for GlobalTheory.HomWtBd.sizeSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:56:52.73952+00:00
-- url     : https://prove2.me/submissions/faf60b4c-77e7-4ca3-951e-d8a7a945daed

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_d8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionStatementStatement
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentMetricFromSectionStatement
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeStatement
import Theorems.hex_69.hex_f8.Thm_GlobalTheory_HomWtBd_bddAbove_of_ext
import Theorems.hex_2d.hex_c7.Thm_GlobalTheory_HomWtBd_mul_le_abs_of_norm_le
import Theorems.hex_9d.hex_8d.Thm_GlobalTheory_HomWtBd_dom_fund
import Theorems.hex_fc.hex_29.Thm_GlobalTheory_HomWtBd_norm_fund_le
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a1.hex_da.Thm_GlobalTheory_GradedCompare_Cmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_78.hex_82.Thm_GlobalTheory_HodgeLogBd_abs_ph_le_log
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_LogDescent_key
import Theorems.hex_13.hex_c9.Thm_GlobalTheory_Mean4O_Setup_CoreWith_two_mul_chg
import Theorems.hex_4c.hex_31.Thm_GlobalTheory_Mean4O_Setup_Core_exp_le_r
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e3.hex_c3.Thm_GlobalTheory_T_component_metric_from_section
import Theorems.hex_25.hex_81.Thm_GlobalTheory_T_extension_statement
import Theorems.hex_e1.hex_82.Thm_GlobalTheory_T_fibre_size_and_range_bound
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
open GlobalTheory GlobalTheory.HomWtBd
open GlobalTheory.ShFam
namespace GlobalTheory.HomWtBd
theorem _root_.solution : Hypotheses2 → HypothesesH → SizeSt := by
  intro h1 h2 D O x P hC hf hR
  obtain ⟨A, T, H, ⟨R⟩⟩ := hR
  have hCore : O.Core := ⟨x, P, hC⟩
  have key : ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (τ : D.what₂.Tau) (i : Fin O.N), ∃ G : ℝ, 0 ≤ G ∧
      ∀ y ∈ offBd O.Φ c σ, -(G * Real.log (O.met.r c σ y)) ≤ psi O x c σ τ i y ∧ psi O x c σ τ i y ≤ G := by
    intro c σ τ i
    obtain ⟨C₁, hC₁⟩ := GlobalTheory.HodgeLogBd.abs_ph_le_log h1 h2 D O hCore hf A T H R c
    obtain ⟨-, hsm, hpsh, C₂, hC₂⟩ := (GlobalTheory.T.fibre_size_and_range_bound h1 h2 D O hCore hf A T H R c).1
    obtain ⟨a, rfl⟩ := (R.man c).ε.surjective σ
    have hnorm := norm_fund_le (D := D) τ i
    have hre : ∀ z, z ∉ (T.M c).Z a → 0 ≤ Real.log ((T.M c).r a z) := fun z hz =>
      Real.log_nonneg (by linarith [Real.add_one_le_exp 1, ((T.M c).bd a).2.2.2.2.2.1 z hz])
    obtain ⟨-, L, s, hB, n, W, hW⟩ := GlobalTheory.T.component_metric_from_section D O hCore A T H R c a
    obtain ⟨B, hBd⟩ := bddAbove_of_ext GlobalTheory.T.extension_statement ((T.M c).A a) ((T.M c).Z a) ((T.M c).bd a).1 ((T.M c).r a) L s hB
      W hW ((T.F c).th (fund τ i) a) (T.th_pot c _ a) ((T.F c).ph (fund τ i) a) (hsm _ a) (hpsh _ (dom_fund τ i) a)
      |C₂| fun z hz => by
        have l := (hC₂ (fund τ i) a z hz).1
        have l' := (abs_le.1 l).2
        have hz0 := hre z hz
        have : C₂ * ‖fund τ i‖ ≤ |C₂| := mul_le_abs_of_norm_le C₂ hnorm
        calc (T.F c).ph (fund τ i) a z ≤ C₂ * ‖fund τ i‖ * Real.log ((T.M c).r a z) := l.trans' (le_abs_self _)
          _ ≤ |C₂| * Real.log ((T.M c).r a z) := mul_le_mul_of_nonneg_right this hz0
    refine ⟨2 * |C₁| + 2 * |B|, by positivity, fun y hy => ?_⟩
    set z := ((R.man c).pt a).symm y with hzdef
    have hyz : (R.man c).pt a z = y := Homeomorph.apply_symm_apply _ _
    have hz : z ∉ (T.M c).Z a := by
      rw [(R.an c).Z a z, hyz]
      exact hy
    have hph : (T.F c).ph (fund τ i) a z = O.chg c none (fund τ i) _ y := by
      have := (R.an c).ph (fund τ i) a z hz
      rw [hyz] at this
      exact this
    have hr : (T.M c).r a z = O.met.r c _ y := by
      rw [(R.an c).r a z hz, hyz]
    have hpsi : psi O x c ((R.man c).ε a) τ i y = 2 * (T.F c).ph (fund τ i) a z := by
      rw [hph]
      exact (hC.two_mul_chg c _ _ y).symm
    have hz0 := hre z hz
    have k1 : |(T.F c).ph (fund τ i) a z| ≤ |C₁| * Real.log ((T.M c).r a z) :=
      (hC₁ _ a z hz).trans (mul_le_mul_of_nonneg_right (mul_le_abs_of_norm_le C₁ hnorm) hz0)
    have l1 := abs_le.1 k1
    have l4 := hBd z hz
    have hB0 : 0 ≤ |B| * Real.log ((T.M c).r a z) := mul_nonneg (abs_nonneg _) hz0
    rw [hpsi, ← hr]
    constructor
    · linarith [l1.1, hB0]
    · linarith [l4, le_abs_self B, abs_nonneg C₁]
  choose G hG0 hG using key
  refine ⟨∑ k : O.s.Comp × (D.what₂.LL →+* ℂ) × D.what₂.Tau × Fin O.N, G k.1 k.2.1 k.2.2.1 k.2.2.2,
    Finset.sum_nonneg fun _ _ => hG0 _ _ _ _, fun c σ τ i y hy => ?_⟩
  have hle : G c σ τ i ≤ ∑ k : O.s.Comp × (D.what₂.LL →+* ℂ) × D.what₂.Tau × Fin O.N, G k.1 k.2.1 k.2.2.1 k.2.2.2 :=
    Finset.single_le_sum (f := fun k : O.s.Comp × (D.what₂.LL →+* ℂ) × D.what₂.Tau × Fin O.N => G k.1 k.2.1 k.2.2.1 k.2.2.2)
      (fun k _ => hG0 _ _ _ _) (Finset.mem_univ (c, σ, τ, i))
  have hlog : 0 ≤ Real.log (O.met.r c σ y) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp 1, hCore.exp_le_r c σ y])
  obtain ⟨l, u⟩ := hG c σ τ i y hy
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hle hlog], u.trans hle⟩
end GlobalTheory.HomWtBd
