-- Prove2me | solution 1 for BN.det_submatrix_eq_zero_of_not_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:33.759811+00:00
-- url     : https://prove2.me/submissions/1d0bf4cd-cf50-4151-9698-0f7716d72541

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
omit [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {k : ℕ}
    (A : Matrix m n ℝ) {I : Fin k → m} {J : Fin k → n}
    (h : ¬ Injective I ∨ ¬ Injective J) : (A.submatrix I J).det = 0 := by
  rcases h with hI | hJ
  · obtain ⟨i, j, hf, hij⟩ := not_injective_iff.mp hI
    exact det_zero_of_row_eq hij (funext fun _ ↦ by simp [hf])
  · obtain ⟨i, j, hg, hij⟩ := not_injective_iff.mp hJ
    exact det_zero_of_column_eq hij (fun _ ↦ by simp [hg])
end BN
