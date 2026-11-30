-- Prove2me | solution 1 for ColomboGeneralK2.Odd.isTotallyNonnegative_transpose_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:16.995951+00:00
-- url     : https://prove2.me/submissions/008f1d62-3c3a-4f82-9a8e-4869022a5e3f

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_28.hex_91.Thm_ColomboGeneralK2_Odd_matrixMinor_transpose

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {r c : Nat}
    (A : Matrix (Fin r) (Fin c) ℝ) :
    IsTotallyNonnegative A.transpose ↔ IsTotallyNonnegative A := by
  constructor
  · intro h k rows cols
    rw [← matrixMinor_transpose]
    exact h k cols rows
  · intro h k rows cols
    rw [matrixMinor_transpose]
    exact h k cols rows
end ColomboGeneralK2.Odd
