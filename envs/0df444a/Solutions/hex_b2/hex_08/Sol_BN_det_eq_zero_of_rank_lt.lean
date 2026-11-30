-- Prove2me | solution 1 for BN.det_eq_zero_of_rank_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:32.893068+00:00
-- url     : https://prove2.me/submissions/d285b541-007e-4509-9f44-feb8fef3e083

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (h : A.rank < r) : A.det = 0 := by
  by_contra h0
  have hli := linearIndependent_rows_of_det_ne_zero h0
  have hr := hli.rank_matrix
  simp only [Fintype.card_fin] at hr
  omega
end BN
