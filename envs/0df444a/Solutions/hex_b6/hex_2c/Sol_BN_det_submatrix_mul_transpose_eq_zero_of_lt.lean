-- Prove2me | solution 1 for BN.det_submatrix_mul_transpose_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:59:42.621495+00:00
-- url     : https://prove2.me/submissions/b8fcd835-5fa3-4814-bdb7-6c40a0bface8

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_e9.hex_37.Thm_BN_det_mul_eq_zero_of_three_lt
import Theorems.hex_04.hex_bc.Thm_BN_submatrix_mul_transpose

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {r : ℕ} (hr : 3 < r)
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    ((X * Yᵀ).submatrix I J).det = 0 := by
  rw [submatrix_mul_transpose]
  exact det_mul_eq_zero_of_three_lt hr _ _
end BN
