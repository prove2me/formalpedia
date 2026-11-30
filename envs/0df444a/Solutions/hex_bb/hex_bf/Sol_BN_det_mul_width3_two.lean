-- Prove2me | solution 1 for BN.det_mul_width3_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:42.946241+00:00
-- url     : https://prove2.me/submissions/8a017f16-e268-454f-b0fc-802d226e6922

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
section
set_option autoImplicit true
open Function Matrix
namespace BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
private lemma succAbove_fin3_zero_zero :
    Fin.succAbove (0 : Fin 3) (0 : Fin 2) = 1 := by decide
private lemma succAbove_fin3_zero_one :
    Fin.succAbove (0 : Fin 3) (1 : Fin 2) = 2 := by decide
private lemma succAbove_fin3_one_zero :
    Fin.succAbove (1 : Fin 3) (0 : Fin 2) = 0 := by decide
private lemma succAbove_fin3_one_one :
    Fin.succAbove (1 : Fin 3) (1 : Fin 2) = 2 := by decide
private lemma succAbove_fin3_two_zero :
    Fin.succAbove (2 : Fin 3) (0 : Fin 2) = 0 := by decide
private lemma succAbove_fin3_two_one :
    Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
variable {ι κ : Type*}
end BN
end

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution (P : Matrix (Fin 2) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 2) ℝ) :
    (P * Q).det =
      (P.submatrix id (Fin.succAbove 0)).det * (Q.submatrix (Fin.succAbove 0) id).det +
      (P.submatrix id (Fin.succAbove 1)).det * (Q.submatrix (Fin.succAbove 1) id).det +
      (P.submatrix id (Fin.succAbove 2)).det * (Q.submatrix (Fin.succAbove 2) id).det := by
  simp only [det_fin_two, mul_apply, submatrix_apply, Fin.sum_univ_three, id_eq,
    succAbove_fin3_zero_zero, succAbove_fin3_zero_one, succAbove_fin3_one_zero,
    succAbove_fin3_one_one, succAbove_fin3_two_zero, succAbove_fin3_two_one]
  ring
end BN
