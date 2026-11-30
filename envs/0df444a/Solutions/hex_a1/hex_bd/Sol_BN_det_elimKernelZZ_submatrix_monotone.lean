-- Prove2me | solution 1 for BN.det_elimKernelZZ_submatrix_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:20:14.679339+00:00
-- url     : https://prove2.me/submissions/8cf8edfc-2556-4541-9d88-d52e32bfddc6

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_40.hex_f2.Thm_BN_det_smul_row_col
import Theorems.hex_da.hex_c7.Thm_BN_monotone_neg_one_div
import Theorems.hex_52.hex_6b.Thm_BN_elimKernelZZ_eq_truncated
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_d1.hex_ca.Thm_BN_IsTotallyNonneg_det_submatrix_monotone
import Theorems.hex_9c.hex_1f.Thm_BN_isTotallyNonneg_truncatedSquare
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    {n : ℕ} {I J : Fin n → Fin k} (hI : Monotone I) (hJ : Monotone J) :
    0 ≤ ((elimKernelZZ t).submatrix I J).det := by
  have hTN : IsTotallyNonneg (truncatedSquare (fun a ↦ -1 / t a) t) :=
    isTotallyNonneg_truncatedSquare (monotone_neg_one_div ht hmono) hmono
  have hfun :
      (elimKernelZZ t).submatrix I J =
        of fun i j ↦ (t (I i) ^ 2) * (1 : ℝ) *
          (truncatedSquare (fun a ↦ -1 / t a) t).submatrix I J i j := by
    ext i j
    simp [submatrix_apply, elimKernelZZ_eq_truncated t ht]
  rw [hfun, det_smul_row_col]
  refine mul_nonneg (mul_nonneg (prod_nonneg fun i _ ↦ sq_nonneg _) (by simp))
    (hTN.det_submatrix_monotone hI hJ)
end BN
