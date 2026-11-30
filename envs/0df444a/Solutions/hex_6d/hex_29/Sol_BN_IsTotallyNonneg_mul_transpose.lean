-- Prove2me | solution 1 for BN.IsTotallyNonneg.mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:58.946136+00:00
-- url     : https://prove2.me/submissions/00248dc9-e969-400a-9ce3-e9bdaaaacc8b

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_b6.hex_2c.Thm_BN_det_submatrix_mul_transpose_eq_zero_of_lt
import Theorems.hex_94.hex_a0.Thm_BN_det_submatrix_mul_transpose_eq_sum_strictMono

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
variable {ι κ : Type*}
namespace BN
namespace IsTotallyNonneg
theorem _root_.solution [LinearOrder ι] [LinearOrder κ]
    {X : Matrix ι (Fin 3) ℝ} {Y : Matrix κ (Fin 3) ℝ}
    (hX : IsTotallyNonneg X) (hY : IsTotallyNonneg Y) :
    IsTotallyNonneg (X * Yᵀ) := by
  intro r I J hI hJ
  by_cases hr : 3 < r
  · simp [det_submatrix_mul_transpose_eq_zero_of_lt hr]
  · rw [det_submatrix_mul_transpose_eq_sum_strictMono]
    exact Finset.sum_nonneg fun S _ ↦
      mul_nonneg (hX r I S.1 hI S.2) (hY r J S.1 hJ S.2)
end IsTotallyNonneg
end BN
