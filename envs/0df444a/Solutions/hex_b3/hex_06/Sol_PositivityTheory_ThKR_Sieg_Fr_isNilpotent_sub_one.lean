-- Prove2me | solution 1 for PositivityTheory.ThKR.Sieg.Fr.isNilpotent_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:21.101682+00:00
-- url     : https://prove2.me/submissions/00786d45-e06c-4fcf-a56f-2dabf8ef4621

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_2d.hex_9b.Thm_PositivityTheory_ThKR_Sieg_sub_one_pow_eq_zero
import Theorems.hex_76.hex_3a.Thm_PositivityTheory_ThKR_Sieg_cT_pow
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_17.hex_8d.Thm_PositivityTheory_ThKR_Sieg_Fr_par
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
namespace PositivityTheory.ThKR.Sieg
namespace Fr
theorem _root_.solution (h : Fr s J X Y) {U : Matrix (Fin n) (Fin n) R} (hU : cT s U * J * U = J)
    {B : Matrix (Fin k) (Fin k) R} (hB : U * X = X * B) (hBt : B.BlockTriangular id) (hd : ∀ i, B i i = 1)
    (A : Matrix (Fin k) (Fin n) R) (hA : ∀ Z : Matrix (Fin n) (Fin n) R, cT s X * J * Z = 0 → (U - 1) * Z = X * (A * Z)) :
    IsNilpotent (U - 1) := by
  obtain ⟨-, h2, h3, h4⟩ := h.par hU hB
  set Q := cT s X * J * (U * Y) with hQdef
  have hP : IsNilpotent (cT s (B - 1)) := ⟨k, by rw [← cT_pow, sub_one_pow_eq_zero hBt hd, cT_zero]⟩
  have hcB : cT s B = 1 + cT s (B - 1) := by rw [cT_sub, _root_.Formalism.UG.cT_one]; abel
  have hQ1 : Q - 1 = -(Q * cT s (B - 1)) := by
    have e := h3
    rw [hcB, Matrix.mul_add, Matrix.mul_one] at e
    rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, e, sub_self]
  have hcomm : Commute Q (cT s (B - 1)) := by
    rw [cT_sub, _root_.Formalism.UG.cT_one]
    exact (show Commute Q (cT s B) from h3.trans h2.symm).sub_right (Commute.one_right Q)
  have hQn : IsNilpotent (Q - 1) := by
    rw [hQ1]
    exact (hcomm.isNilpotent_mul_left hP).neg
  obtain ⟨a, ha⟩ := hQn
  have hXN : cT s X * J * (U - 1) = (Q - 1) * (cT s X * J) := by
    rw [Matrix.mul_sub, Matrix.mul_one, h4, Matrix.sub_mul, Matrix.one_mul]
  have hMN : ∀ m : ℕ, cT s X * J * (U - 1) ^ m = (Q - 1) ^ m * (cT s X * J) := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    | succ m ih => rw [pow_succ', ← Matrix.mul_assoc, hXN, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← pow_succ']
  have hNX1 : (U - 1) * X = X * (B - 1) := by
    rw [Matrix.sub_mul, hB, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  have hNX : ∀ m : ℕ, (U - 1) ^ m * X = X * (B - 1) ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ m ih => rw [pow_succ, Matrix.mul_assoc, hNX1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have h0 : cT s X * J * (U - 1) ^ a = 0 := by rw [hMN, ha, Matrix.zero_mul]
  refine ⟨k + (a + 1), ?_⟩
  rw [pow_add, pow_succ', hA _ h0, ← Matrix.mul_assoc, hNX, sub_one_pow_eq_zero hBt hd, Matrix.mul_zero,
    Matrix.zero_mul]
end Fr
end PositivityTheory.ThKR.Sieg
