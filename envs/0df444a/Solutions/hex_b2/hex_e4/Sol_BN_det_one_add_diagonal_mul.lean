-- Prove2me | solution 1 for BN.det_one_add_diagonal_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:51.831133+00:00
-- url     : https://prove2.me/submissions/24f92f63-4fb3-475f-a274-abd479933c73

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero


attribute [local simp] BN.cVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (M : Matrix n n ℝ) :
    (1 + diagonal d * M).det =
      ∑ s : Finset n, (∏ i ∈ s, d i) *
        (M.submatrix (↑) (↑) : Matrix s s ℝ).det := by
  let Dalt := (detRowAlternating : (n → ℝ) [⋀^n]→ₗ[ℝ] ℝ)
  have hrows :
      (fun i ↦ (1 + diagonal d * M) i) =
        (fun i ↦ d i • M i) + fun i ↦ (1 : Matrix n n ℝ) i := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, mul_apply]
    have hsum : ∑ x, diagonal d i x * M x j = d i * M i j := by
      rw [Fintype.sum_eq_single i]
      · simp [diagonal_apply]
      · intro x hx
        simp [diagonal_apply, hx.symm]
    rw [hsum]
    simp [Pi.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hdetEq : det (1 + diagonal d * M) = Dalt (fun i ↦ (1 + diagonal d * M) i) := rfl
  rw [hdetEq, hrows, Dalt.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsmul :
      s.piecewise (fun i ↦ d i • M i) (fun i ↦ (1 : Matrix n n ℝ) i) =
        fun i ↦ (if i ∈ s then d i else (1 : ℝ)) •
          s.piecewise (fun i ↦ M i) (fun i ↦ (1 : Matrix n n ℝ) i) i := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, Finset.piecewise]
  rw [hsmul, Dalt.map_smul_univ]
  have hprod : (∏ i, if i ∈ s then d i else (1 : ℝ)) = ∏ i ∈ s, d i := by
    rw [Finset.prod_ite]
    simp [Finset.prod_const_one]
  simp only [smul_eq_mul, hprod]
  have hdet := det_piecewise_one_eq_submatrix_det M s
  have hmat :
      (s.piecewise (fun i ↦ M i) (fun i ↦ (1 : Matrix n n ℝ) i) : Matrix n n ℝ) =
        of (s.piecewise M.row (1 : Matrix n n ℝ).row) := by
    ext i j
    simp [Finset.piecewise, Matrix.row]
  rw [hmat]
  have hDalt : Dalt (of (s.piecewise M.row (1 : Matrix n n ℝ).row)) =
      (of (s.piecewise M.row (1 : Matrix n n ℝ).row)).det := rfl
  rw [hDalt, hdet]
end BN
