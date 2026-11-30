-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_bounds.point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:00.291194+00:00
-- url     : https://prove2.me/submissions/837ccba8-20dc-4ec4-8246-35c956cd0426

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
import Theorems.hex_cc.hex_bf.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_scal_psd
import Theorems.hex_2b.hex_e3.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_Btw_inv
import Theorems.hex_54.hex_10.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_Btw_sub
import Theorems.hex_fd.hex_1b.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_Btw_tr
import Theorems.hex_1e.hex_f4.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_psd_blocks
import Theorems.hex_e6.hex_19.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_norm_entry_le
import Theorems.hex_32.hex_3b.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_contDiffAt_inv
import Theorems.hex_69.hex_df.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_norm_fderiv_inv
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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


section
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
namespace PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
section LA
variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
end LA
section An
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type} [Fintype m] [DecidableEq m]
private theorem point_lemma {r x : ℝ} (hr : Real.exp 1 ≤ r) (hx : 1 ≤ x) : r * x ≤ r ^ x := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h0 : 0 < r := by linarith
  have hsplit : r ^ x = r ^ (x - 1) * r := by
    rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
  have h2 : Real.exp (x - 1) ≤ r ^ (x - 1) := by
    rw [← Real.exp_one_rpow]
    exact Real.rpow_le_rpow (Real.exp_pos 1).le hr (by linarith)
  have h3 : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  calc r * x ≤ r * r ^ (x - 1) := mul_le_mul_of_nonneg_left (h3.trans h2) h0.le
    _ = r ^ x := by rw [hsplit]; ring
private theorem point_lemma_2 {n : Type} [Fintype n] [DecidableEq n] {a b R : ℝ} (ha : 0 < a)
    {Z : Matrix n n ℂ} (h : Btw a b Z) (hb : b ≤ R) (haR : 1 ≤ R * a) :
    ((R : ℂ) • (1 : Matrix n n ℂ) - Z).PosSemidef ∧ ((R : ℂ) • Z - 1).PosSemidef := by
  obtain ⟨_, h1, h2⟩ := h
  have hR : 0 < R := by nlinarith
  constructor
  · have e1 : (R : ℂ) • (1 : Matrix n n ℂ) - Z = ((b : ℂ) • 1 - Z) + ((R - b : ℝ) : ℂ) • 1 := by
      push_cast
      rw [sub_smul]
      abel
    rw [e1]
    exact h2.add (scal_psd (by linarith))
  · have e2 : (R : ℂ) • Z - 1 = (R : ℂ) • (Z - (a : ℂ) • 1) + ((R * a - 1 : ℝ) : ℂ) • 1 := by
      push_cast
      rw [smul_sub, smul_smul, sub_smul, one_smul]
      abel
    rw [e2]
    exact (h1.smul (Complex.zero_le_real.mpr hR.le)).add (scal_psd (by linarith))
end An
end PositivityTheory.Xgp.c_bm_exists_bounds
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type} [Fintype m] [DecidableEq m]
namespace PositivityTheory.Xgp.c_bm_exists_bounds
theorem _root_.solution (p q : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ C₀ : ℝ, ∀ (r : ℝ), Real.exp 1 ≤ r →
    ∀ (Γ : V → Matrix (Fin (p + q)) (Fin (p + q)) ℂ) (w : V), (Γ w).PosDef →
    ((Γ w)⁻¹ - (c : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ)).PosSemidef →
    (((C * r : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - (Γ w)⁻¹).PosSemidef →
    (∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => Γ w' a b) w ∧
      ‖fderiv ℝ (fun w' => Γ w' a b) w‖ ≤ C * Real.exp (r / 2)) →
    (∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => blockG (Γ w') a b) w) ∧ ∀ C', C₀ ≤ C' →
      ((((r ^ C' : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - blockG (Γ w)).PosSemidef ∧
      (((r ^ C' : ℝ) : ℂ) • blockG (Γ w) - 1).PosSemidef) ∧
      ∀ a b, ‖fderiv ℝ (fun w' => blockG (Γ w') a b) w‖ ≤ C' * r ^ C' * Real.exp (r / 2) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  refine ⟨2 + C + c⁻¹ + (q : ℝ) ^ 2 * C ^ 3, ?_⟩
  intro r hr Γ w hP hlo hhi hd
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hCr : 0 < C * r := by positivity
  have hom : Function.Injective (omEmb p q) := by
    intro a b h
    have := congrArg Fin.val h
    simp only [omEmb] at this
    exact Fin.ext this
  have hwm : Function.Injective (wEmb p q) := by
    intro a b h
    have := congrArg Fin.val h
    simp only [wEmb] at this
    exact Fin.ext (by omega)
  have hB : Btw (C * r)⁻¹ c⁻¹ (Γ w) := by
    have h0 : Btw c (C * r) (Γ w)⁻¹ := ⟨hP.inv, hlo, hhi⟩
    have h1 := h0.inv hc hCr
    rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne')] at h1
  have hY : Btw (C * r)⁻¹ c⁻¹ (wBlock (Γ w)) := hB.sub (wEmb p q) hwm
  have hO : Btw (C * r)⁻¹ c⁻¹ (omBlock (Γ w))ᵀ := (hB.sub (omEmb p q) hom).tr
  have hX : Btw c (C * r) ((omBlock (Γ w))ᵀ⁻¹) := by
    have h1 := hO.inv (inv_pos.mpr hCr) (inv_pos.mpr hc)
    simpa only [inv_inv] using h1
  have hA : ∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => (omBlock (Γ w'))ᵀ a b) w :=
    fun a b => (hd (omEmb p q b) (omEmb p q a)).1
  have hdet : ((omBlock (Γ w))ᵀ).det ≠ 0 := hO.1.det_pos.ne'
  have hβ : ∀ a b, ‖((omBlock (Γ w))ᵀ)⁻¹ a b‖ ≤ C * r :=
    norm_entry_le hX.1.posSemidef (by exact_mod_cast hX.2.2)
  have hδ : ∀ a b, ‖fderiv ℝ (fun w' => (omBlock (Γ w'))ᵀ a b) w‖ ≤ C * Real.exp (r / 2) :=
    fun a b => (hd (omEmb p q b) (omEmb p q a)).2
  have key : ∀ i j : Fin q ⊕ Fin p,
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w' => Matrix.fromBlocks ((omBlock (Γ w'))ᵀ⁻¹) 0 0 (wBlock (Γ w')) i j) w ∧
      ‖fderiv ℝ (fun w' => Matrix.fromBlocks ((omBlock (Γ w'))ᵀ⁻¹) 0 0 (wBlock (Γ w')) i j) w‖ ≤
        max ((q : ℝ) ^ 2 * ((C * r) ^ 2 * (C * Real.exp (r / 2)))) (C * Real.exp (r / 2)) := by
    have hpos : 0 ≤ max ((q : ℝ) ^ 2 * ((C * r) ^ 2 * (C * Real.exp (r / 2)))) (C * Real.exp (r / 2)) :=
      le_max_of_le_right (by positivity)
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁]
      refine ⟨contDiffAt_inv hA hdet i j, le_max_of_le_left ?_⟩
      have := norm_fderiv_inv hA hdet hβ hδ i j
      simpa using this
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      refine ⟨contDiffAt_const, ?_⟩
      simpa using hpos
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      refine ⟨contDiffAt_const, ?_⟩
      simpa using hpos
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact ⟨(hd (wEmb p q i) (wEmb p q j)).1, le_max_of_le_right (hd (wEmb p q i) (wEmb p q j)).2⟩
  refine ⟨fun a b => (key ((blockEquiv p q).symm a) ((blockEquiv p q).symm b)).1, ?_⟩
  intro C' hC'
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  have hq : 0 ≤ (q : ℝ) ^ 2 * C ^ 3 := by positivity
  have hC'1 : 1 ≤ C' := by linarith
  have hrC := point_lemma hr hC'1
  have hR0 : 0 < r ^ C' := Real.rpow_pos_of_pos hr0 C'
  have hR1 : C * r ≤ r ^ C' := by nlinarith
  have hR2 : c⁻¹ ≤ r ^ C' := by nlinarith
  have hRc : 1 ≤ r ^ C' * c := by
    have := mul_le_mul_of_nonneg_right hR2 hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at this
  have hRcr : 1 ≤ r ^ C' * (C * r)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hCr]
    linarith
  have hr2 : r ^ 2 ≤ r ^ C' := by
    have := Real.rpow_le_rpow_of_exponent_le hr1 (show (2 : ℝ) ≤ C' by linarith)
    simpa using this
  obtain ⟨hX1, hX2⟩ := point_lemma_2 hc hX hR1 hRc
  obtain ⟨hY1, hY2⟩ := point_lemma_2 (inv_pos.mpr hCr) hY hR2 hRcr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have e1 : ((r ^ C' : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - blockG (Γ w) =
        (Matrix.fromBlocks (((r ^ C' : ℝ) : ℂ) • 1 - (omBlock (Γ w))ᵀ⁻¹) 0 0
          (((r ^ C' : ℝ) : ℂ) • 1 - wBlock (Γ w))).submatrix (blockEquiv p q).symm (blockEquiv p q).symm := by
      rw [← Matrix.submatrix_one_equiv (blockEquiv p q).symm]
      ext a b
      simp only [blockG, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply]
      generalize (blockEquiv p q).symm a = i
      generalize (blockEquiv p q).symm b = j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
    rw [e1]
    exact (psd_blocks hX1 hY1).submatrix _
  · have e2 : ((r ^ C' : ℝ) : ℂ) • blockG (Γ w) - 1 =
        (Matrix.fromBlocks (((r ^ C' : ℝ) : ℂ) • (omBlock (Γ w))ᵀ⁻¹ - 1) 0 0
          (((r ^ C' : ℝ) : ℂ) • wBlock (Γ w) - 1)).submatrix (blockEquiv p q).symm (blockEquiv p q).symm := by
      rw [← Matrix.submatrix_one_equiv (blockEquiv p q).symm]
      ext a b
      simp only [blockG, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply]
      generalize (blockEquiv p q).symm a = i
      generalize (blockEquiv p q).symm b = j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
    rw [e2]
    exact (psd_blocks hX2 hY2).submatrix _
  · intro a b
    refine (key ((blockEquiv p q).symm a) ((blockEquiv p q).symm b)).2.trans (max_le ?_ ?_)
    · have hE := Real.exp_pos (r / 2)
      have h1 : (q : ℝ) ^ 2 * C ^ 3 * r ^ 2 ≤ C' * r ^ C' := by
        have : (q : ℝ) ^ 2 * C ^ 3 ≤ C' := by linarith [inv_pos.mpr hc]
        exact mul_le_mul this hr2 (by positivity) (by linarith)
      calc (q : ℝ) ^ 2 * ((C * r) ^ 2 * (C * Real.exp (r / 2)))
          = (q : ℝ) ^ 2 * C ^ 3 * r ^ 2 * Real.exp (r / 2) := by ring
        _ ≤ C' * r ^ C' * Real.exp (r / 2) := mul_le_mul_of_nonneg_right h1 hE.le
    · have hE := Real.exp_pos (r / 2)
      have h1 : C ≤ C' * r ^ C' := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hE.le
end PositivityTheory.Xgp.c_bm_exists_bounds
