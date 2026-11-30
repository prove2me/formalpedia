-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.det_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:56.15492+00:00
-- url     : https://prove2.me/submissions/0d5ef96a-be61-4a17-91c1-2d031cdb4dc2

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
omit [IsAlgClosed C] [CharZero C] [Fact p.Prime]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hv : v.Integers R) {g : ℕ} (eqv : I ≃ Fin g ⊕ Fin g) (Hm : Matrix (Fin g) I R) (Eg Ei : Matrix I I R)
    (hEt : Egᵀ = -Eg) (hEi : Ei * Eg = 1) (hiso : Hm * Ei * Hmᵀ = 0) (Yy : Matrix I (Fin g) R) (c s : R)
    (hs : v (algebraMap R C s) < 1) (U : Matrix (Fin g) (Fin g) R) (hY : Hm * Yy = c • (1 + s • U)) :
    v (algebraMap R C ((Matrix.fromRows Hm (Yyᵀ * Eg)).submatrix eqv id).det) = v (algebraMap R C c) ^ g := by
  have hEi' : Eg * Ei = 1 := mul_eq_one_comm.1 hEi
  have h1 : ((Matrix.fromRows Hm (Yyᵀ * Eg)).submatrix eqv id) * Ei * ((Matrix.fromRows Hm (Yyᵀ * Eg)).submatrix eqv id)ᵀ =
      (Matrix.fromRows Hm (Yyᵀ * Eg) * Ei * (Matrix.fromRows Hm (Yyᵀ * Eg))ᵀ).submatrix eqv eqv := by
    generalize Matrix.fromRows Hm (Yyᵀ * Eg) = Φ
    ext i j; simp [Matrix.mul_apply]
  have h2 : Matrix.fromRows Hm (Yyᵀ * Eg) * Ei * (Matrix.fromRows Hm (Yyᵀ * Eg))ᵀ * Matrix.fromBlocks 0 1 1 0 =
      Matrix.fromBlocks (-(Hm * Yy)) 0 (Yyᵀ * Eg * Ei * (Yyᵀ * Eg)ᵀ) (Hm * Yy)ᵀ := by
    rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply, hiso]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
    congr 1
    · rw [Matrix.transpose_mul, hEt, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
        ← Matrix.mul_assoc Ei, hEi, Matrix.one_mul]
    · rw [Matrix.mul_assoc Yyᵀ, hEi', Matrix.mul_one, Matrix.transpose_mul]
  have h3 : IsUnit (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R).det :=
    Matrix.isUnit_det_of_left_inverse (B := Matrix.fromBlocks 0 1 1 0) (by
      rw [Matrix.fromBlocks_multiply]; simp)
  have h4 : IsUnit Ei.det := Matrix.isUnit_det_of_right_inverse hEi
  have h5 : v (algebraMap R C (1 + s • U).det) = 1 := by
    rw [Matrix.det_one_add_smul, map_add (algebraMap R C), map_add (algebraMap R C), map_one, add_assoc]
    refine v.map_one_add_of_lt (v.map_add_lt ?_ ?_)
    · rw [map_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hv.map_le_one _) zero_le hs
    · rw [map_mul, map_mul, sq, map_mul, map_mul, ← mul_assoc]
      exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one₀ (hv.map_le_one _) zero_le hs.le) zero_le hs
  have h6 : v (algebraMap R C (Hm * Yy).det) = v (algebraMap R C c) ^ g := by
    rw [hY, Matrix.det_smul, map_mul, map_mul, h5, mul_one, map_pow, map_pow, Fintype.card_fin]
  have e1 := congrArg (fun M => v (algebraMap R C M.det)) h1
  have e2 := congrArg (fun M => v (algebraMap R C M.det)) h2
  simp only [Matrix.det_submatrix_equiv_self] at e1
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_neg, map_mul, map_mul,
    hv.one_of_isUnit h3, mul_one, ← e1] at e2
  simp only [Matrix.det_mul _ Ei, Matrix.det_mul _ (Matrix.transpose _), Matrix.det_transpose, map_mul, h6,
    hv.one_of_isUnit h4, map_pow, map_neg, map_one, Valuation.map_neg, one_pow, one_mul, mul_one] at e2
  exact (mul_self_inj zero_le zero_le).1 e2
end PositivityTheory.Xgn.TestGroupPoint
