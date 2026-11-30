-- Prove2me | solution 1 for BN.N_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:37:56.727624+00:00
-- url     : https://prove2.me/submissions/7e01e92f-9af0-4dfa-8cc1-b45e2a8e0f34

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
import Theorems.hex_37.hex_7d.Thm_BN_N_eq_det_one_add
import Theorems.hex_a0.hex_1d.Thm_BN_W_isTotallyNonneg
import Theorems.hex_b2.hex_e4.Thm_BN_det_one_add_diagonal_mul
import Theorems.hex_53.hex_3c.Thm_BN_IsTotallyNonneg_det_principal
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
theorem _root_.solution (x : ℝ) (hq : ∀ i, 0 < q i) (hx : 0 ≤ x)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    1 ≤ N t q x := by
  rw [N_eq_det_one_add t q hq x, det_one_add_diagonal_mul]
  have hW := W_isTotallyNonneg t x hx htmono htpos
  have hnn : ∀ s : Finset (Fin k),
      0 ≤ (∏ i ∈ s, q i) * ((W t x).submatrix (↑) (↑) : Matrix s s ℝ).det := by
    intro s
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hq i).le) (hW.det_principal s)
  have hempty :
      (∏ i ∈ (∅ : Finset (Fin k)), q i) *
          ((W t x).submatrix (↑) (↑) :
            Matrix {x : Fin k // x ∈ (∅ : Finset (Fin k))}
              {x : Fin k // x ∈ (∅ : Finset (Fin k))} ℝ).det = 1 := by
    simp [det_isEmpty]
  exact hempty.symm.trans_le
    (Finset.single_le_sum (fun s _ ↦ hnn s) (Finset.mem_univ ∅))
end BN
