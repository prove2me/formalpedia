-- Prove2me | solution 1 for GlobalTheory.RunJoin.exists_genOK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:35.956125+00:00
-- url     : https://prove2.me/submissions/65b76e60-ccdf-4bcf-bef6-1d24674781e7

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageTwoLeLAndSigns
import Definitions.hex_5c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PageRowsOfLe
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightsBelow
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeExpOfLogLe
import Definitions.hex_ea.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogLeOfLePowMulPow
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBounds
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledFamily
import Definitions.hex_42.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSize
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogTwoMulCountLeMulSize
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GamAtOfLawsCore
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SizePageRowsOfSizePageAt
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LowerBoundAtFramesFamilyWithScaledThetaRulesStatement
import Definitions.hex_1d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortThetaFamilyWithBlockPolynomialRulesStatement
import Definitions.hex_47.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ScaledThetaLatticeGeneratorsNoCommonZeroStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependentStatement
import Definitions.hex_ae.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGenerators
import Theorems.hex_ed.hex_a0.Thm_GlobalTheory_RunIn_frn_le_size_sub_one
import Theorems.hex_4a.hex_33.Thm_GlobalTheory_RunIn_gamAt_of_lawsCore
import Theorems.hex_e7.hex_16.Thm_GlobalTheory_RunIn_log_two_mul_count_le_mul_size
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_RunIn_sOf_ne_zero_and_log_bounds
import Theorems.hex_65.hex_65.Thm_GlobalTheory_RunIn_sW_eq_sOf
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_RunIn_sup_bounds_le_Gc
import Theorems.hex_71.hex_ba.Thm_GlobalTheory_RunJoin_log_le_of_le_two_mul_pow
import Theorems.hex_d2.hex_01.Thm_GlobalTheory_RunJoin_tiedW_scaledFamily
import Theorems.hex_5a.hex_03.Thm_GlobalTheory_RunWeights_weights_below
import Theorems.hex_b7.hex_70.Thm_GlobalTheory_T_exists_short_thetaFamily_with_block_polynomial_rules
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_T_harmonic_germ_value_chart_independent
import Theorems.hex_58.hex_8d.Thm_GlobalTheory_T_lower_bound_at_frames_family_with_scaled_thetaRules
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_T_scaledThetaLattice_generators_noCommonZero
import Theorems.hex_fd.hex_3c.Thm_GlobalTheory_T_scaledThetaLattice_le_supLattice_every_weight
import Theorems.hex_b8.hex_07.Thm_GlobalTheory_T_thetaRunParameters_at_typePrimes_product
import Theorems.hex_18.hex_bb.Thm_GlobalTheory_pageRows_of_le
import Theorems.hex_71.hex_c5.Thm_GlobalTheory_pageRows_of_pageAt
import Theorems.hex_e7.hex_af.Thm_GlobalTheory_page_two_le_L_and_signs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory.RunIn GlobalTheory.BlockTh
namespace GlobalTheory.RunJoin
private theorem containsTh_of_eq_smul {D : D7} {T : Top D} (j : ℕ) {n N : ℕ}
    (P₁ : MvPolynomial (LtN (T.Q.Dw j) n) T.Q.c.F) (s : T.Q.c.F) (u v : Fin N → T.R j)
    (huv : ∀ k p y, v k p y = algebraMap T.Q.c.F _ s * u k p y)
    (hc : ContainsTh (T.Q.Xo j) T.Q.c (T.nab j) 1 P₁ u) : ContainsTh (T.Q.Xo j) T.Q.c (T.nab j) s P₁ v := by
  obtain ⟨jb, hjb, hq⟩ := hc
  refine ⟨jb, hjb, fun q => ?_⟩
  obtain ⟨f, hf, hfe⟩ := hq q
  refine ⟨f, hf, fun p y => ?_⟩
  rw [huv, hfe, map_one, one_mul]
end GlobalTheory.RunJoin
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory.RunIn GlobalTheory.BlockTh
open GlobalTheory GlobalTheory.RunJoin
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ), GlobalTheory.PtTie.Oriented T EX → PageOK large₂ (recPJ h j hj) H C2 A2 CT ka wL wF Tn nP nW h0 → ∃ G : GlobalFamilyData (recPJ h j hj) ka wL wF, GenOK h j hj large₂ G (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) (cc D large₂ C2 A2 7 wL) := by
  intro D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hOr hP
  have hC := GlobalTheory.T.harmonic_germ_value_chart_independent
  have hGam : GamAt T.toCore := GlobalTheory.RunIn.gamAt_of_lawsCore D T.toCore h.toLawsCore
  obtain ⟨hrows, -⟩ := GlobalTheory.pageRows_of_pageAt D _ _ j (recPJ h j hj) large₂ H C2 A2 7 CT ka wL wF Tn nP nW h0
    hP.hyp hP.page hP.ck
  obtain ⟨hL, -, hr6, hlam, -, -⟩ := GlobalTheory.page_two_le_L_and_signs D _ _ j (recPJ h j hj) large₂ H C2 A2 7 CT ka wL wF Tn
    nP nW h0 hP.hyp hrows
  obtain ⟨hw4, -⟩ := GlobalTheory.RunWeights.weights_below D _ _ j (recPJ h j hj) large₂ H C2 A2 7 CT ka wL wF Tn nP nW h0 hj.1
    hP.hyp
  obtain ⟨hDF, hnk, hrn, hlast⟩ := hw4 wL (by simp)
  have hrowsL := GlobalTheory.pageRows_of_le D large₂ j ka wL (by linarith) hDF hnk hrows
  have hS := GlobalTheory.RunIn.sW_eq_sOf (recB h.toLawsCore) hinj EX p ka wL wF Tn
  have hsOf := GlobalTheory.RunIn.sOf_ne_zero_and_log_bounds D (recB h.toLawsCore) hinj EX j wL
  have hsupp : EtaleWeightGaps.PageSupp D large₂ (recB h.toLawsCore) C2 A2 nW (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) wL :=
    ⟨hP.p13, fun σ => by rw [hS]; exact (hsOf.2 σ).2.2.1, hP.frd, hP.r8, hP.df⟩
  obtain ⟨hC1, hA1, hCc, hAc, hCR, h12⟩ := hP.tie
  have htie : TieC (⟨0, 2, 0, 2, 0, 2, 0, 4, 7⟩ : KAdm) H 1 4 0 11 C2 A2 7 :=
    ⟨hC1, hA1, hCc, hAc, hCR, rfl, rfl, h12, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨-, -, -, hfrr⟩ := GlobalTheory.T.thetaRunParameters_at_typePrimes_product D _ _ j (recPJ h j hj) _ 1 4 0 11
    (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) large₂ H C2 A2 7 CT ka wL wF Tn nP nW h0 hP.hyp htie hP.page hsupp
  obtain ⟨N, w0, P₁, hharm, hblk, hcont, hspan, hNle, hsup⟩ :=
    GlobalTheory.T.exists_short_thetaFamily_with_block_polynomial_rules hC D T h hGam large₂ j hj wL hrowsL hL hrn hlast hfrr
  have hO : OPO large₂ (recB h.toLawsCore) := by
    obtain ⟨-, hSet, -⟩ := hP.hyp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hO, -⟩ := hSet
    exact hO
  have hN0 : 0 < N := by
    obtain ⟨jb, -, -⟩ := hcont
    exact Fin.pos (jb 0)
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
  have hn0 : 0 < wL.n := by omega
  have hsize : (1 : ℝ) ≤ wL.size := by
    have h1 := GlobalTheory.RunIn.frn_le_size_sub_one wL
    have h2 : (0 : ℝ) ≤ ((D.R.f * D.R.r * wL.n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hM : (recPJ h j hj).WWc (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn).sW wL ≤
      (recB h.toLawsCore).Mlat j wL := by
    rw [hS]
    exact GlobalTheory.T.scaledThetaLattice_le_supLattice_every_weight D T h j hj hinj EX hOr wL
  have hNlog := GlobalTheory.RunIn.log_two_mul_count_le_mul_size D (recB h.toLawsCore) large₂ j wL (N' + 1)
    (38 * large₂.sc.L + PO D large₂) hL hn0 hrowsL hO le_rfl hNle
  have ha : 0 ≤ lamStar D * wL.size := mul_nonneg hlam (by linarith)
  have hs : ∀ σ : (recB h.toLawsCore).KO →+* ℂ,
      Real.log ‖σ ((scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn).sW : (recB h.toLawsCore).KO)‖ ≤
        lamStar D * wL.size := fun σ => by
    rw [hS]
    exact (hsOf.2 σ).2.2.2
  have hGc := (GlobalTheory.RunIn.sup_bounds_le_Gc D (recB h.toLawsCore) large₂ j wL D.host.pde hL hn0).2.2
  have hpde : 0 ≤ Real.log (D.host.pde : ℝ) := Real.log_natCast_nonneg _
  have hfin : 0 ≤ Real.log (Module.finrank ℚ (recB h.toLawsCore).KO : ℝ) := Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |((NumberField.discr (recB h.toLawsCore).KO : ℤ) : ℝ)| /
      Module.finrank ℚ (recB h.toLawsCore).KO :=
    div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
  have hZ : 0 ≤ Zb D large₂ := by
    unfold Zb
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
  have hGg : WeightAlgebra.Gc large₂ (recB h.toLawsCore) (1009 * Zb D large₂) D.host.pde ≤ gcR large₂ (recB h.toLawsCore) := by
    unfold gcR
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hT := tiedW_scaledFamily (recPJ h j hj) ka wL wF (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) w0
    (lamStar D * wL.size) _ (gcR large₂ (recB h.toLawsCore)) (38 * large₂.sc.L + PO D large₂) ha
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ) (by linarith))
      (mul_nonneg (by positivity) (by linarith))) (mul_nonneg (by norm_num) hfin)) hdisc) (by norm_num))
    hs hspan hsup (by nlinarith) hM hNlog
  refine ⟨scaledFamily (recPJ h j hj) ka wL wF (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) w0 _, hT,
    Nat.succ_pos N', ?_, ?_, ?_⟩
  · show Real.log ((N' + 1 : ℕ) : ℝ) ≤ nbR large₂ wL
    have hl := log_le_of_le_two_mul_pow (Nat.succ_pos N') hNle
    unfold nbR
    push_cast at hl ⊢
    linarith [hO.1]
  · exact GlobalTheory.T.scaledThetaLattice_generators_noCommonZero hC D T h EX j hj (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) large₂ H C2 A2 7 CT ka wL wF
      Tn nP nW h0 _ _ hP.hyp (by rw [hS]; exact hsOf.1) _ hT
  · exact GlobalTheory.T.lower_bound_at_frames_family_with_scaled_thetaRules hC D T h EX j hj _ 1 4 0 11 (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) large₂ H C2 A2 7 CT
      ka wL wF Tn nP nW h0 hP.hyp htie hP.page hsupp P₁ hharm hblk N' _
      (containsTh_of_eq_smul j P₁ _ _ _ (fun k q y => by
        simp only [scaledFamily]
        try rw [Submodule.coe_smul_of_tower]
        try rw [Submodule.coe_smul]
        try rw [SetLike.val_smul]
        simp only [Pi.smul_apply]
        exact Algebra.smul_def _ _) hcont) (p14R wL) (le_max_right _ _)
