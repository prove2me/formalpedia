-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_bounds.norm_fderiv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:55:51.217133+00:00
-- url     : https://prove2.me/submissions/5128b602-b60e-4abe-9a58-9b1f8c6d84fe

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
import Theorems.hex_41.hex_66.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_contDiffAt_det
import Theorems.hex_32.hex_3b.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_contDiffAt_inv
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type} [Fintype m] [DecidableEq m]
namespace PositivityTheory.Xgp.c_bm_exists_bounds
theorem _root_.solution {A : V → Matrix m m ℂ} {w : V}
    (h : ∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => A w' a b) w) (hd : (A w).det ≠ 0) {β δ : ℝ}
    (hβ : ∀ a b, ‖(A w)⁻¹ a b‖ ≤ β) (hδ : ∀ a b, ‖fderiv ℝ (fun w' => A w' a b) w‖ ≤ δ) (a b : m) :
    ‖fderiv ℝ (fun w' => (A w')⁻¹ a b) w‖ ≤ (Fintype.card m) ^ 2 * (β ^ 2 * δ) := by
  set E : m → m → V →L[ℝ] ℂ := fun i j => fderiv ℝ (fun w' => (A w')⁻¹ i j) w with hEdef
  set D : m → m → V →L[ℝ] ℂ := fun i j => fderiv ℝ (fun w' => A w' i j) w with hDdef
  have hdA : ∀ i j, DifferentiableAt ℝ (fun w' => A w' i j) w := fun i j =>
    (h i j).differentiableAt (by simp)
  have hdB : ∀ i j, DifferentiableAt ℝ (fun w' => (A w')⁻¹ i j) w := fun i j =>
    (contDiffAt_inv h hd i j).differentiableAt (by simp)
  have hev : ∀ᶠ w' in nhds w, (A w').det ≠ 0 := (contDiffAt_det h).continuousAt.eventually_ne hd
  have key : ∀ i j, ∑ c, A w i c • E c j = -∑ c, (A w)⁻¹ c j • D i c := by
    intro i j
    have h0 := HasFDerivAt.sum (u := Finset.univ) fun c _ =>
      (hdA i c).hasFDerivAt.mul (hdB c j).hasFDerivAt
    have h1 : HasFDerivAt (fun w' => ∑ c, A w' i c * (A w')⁻¹ c j)
        (∑ c, (A w i c • E c j + (A w)⁻¹ c j • D i c)) w :=
      h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => by simp [Finset.sum_apply])
    have hc : (fun w' => ∑ c, A w' i c * (A w')⁻¹ c j) =ᶠ[nhds w] fun _ => (1 : Matrix m m ℂ) i j := by
      filter_upwards [hev] with w' hw'
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hw')]
    have h2 := (hasFDerivAt_const (𝕜 := ℝ) ((1 : Matrix m m ℂ) i j) w).congr_of_eventuallyEq hc
    have h3 := h1.unique h2
    rw [Finset.sum_add_distrib] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have hBM : (A w)⁻¹ * A w = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have hE : E a b = -∑ i, ∑ c, ((A w)⁻¹ a i * (A w)⁻¹ c b) • D i c := by
    calc E a b = ∑ c, ((A w)⁻¹ * A w) a c • E c b := by
          rw [hBM]; simp [Matrix.one_apply]
      _ = ∑ i, (A w)⁻¹ a i • ∑ c, A w i c • E c b := by
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [key, Finset.smul_sum, smul_neg, smul_smul, Finset.sum_neg_distrib]
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ a b)
  show ‖E a b‖ ≤ _
  rw [hE, norm_neg]
  calc ‖∑ i, ∑ c, ((A w)⁻¹ a i * (A w)⁻¹ c b) • D i c‖
      ≤ ∑ i : m, ∑ c : m, β ^ 2 * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_smul, norm_mul, sq]
        exact mul_le_mul (mul_le_mul (hβ a i) (hβ c b) (norm_nonneg _) hβ0) (hδ i c) (norm_nonneg _)
          (mul_nonneg hβ0 hβ0)
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
end PositivityTheory.Xgp.c_bm_exists_bounds
