-- Prove2me | solution 1 for BN.det_submatrix_mul_transpose_eq_sum_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:14:39.108323+00:00
-- url     : https://prove2.me/submissions/e4a74c7f-e398-4424-bb0a-705c4492d3be

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_07.hex_a4.Thm_BN_det_mul_eq_sum_strictMono_width3
import Theorems.hex_04.hex_bc.Thm_BN_submatrix_mul_transpose

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {r : ℕ}
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    ((X * Yᵀ).submatrix I J).det =
      ∑ S : StrictMonoFin3 r,
        (X.submatrix I S.1).det * (Y.submatrix J S.1).det := by
  rw [submatrix_mul_transpose, det_mul_eq_sum_strictMono_width3]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [submatrix_submatrix, Function.comp_id, ← transpose_submatrix, det_transpose,
    submatrix_submatrix, Function.id_comp, Function.comp_id]
end BN
