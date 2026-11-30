-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:48.091772+00:00
-- url     : https://prove2.me/submissions/1e600ac8-c34c-43a5-aac7-5d0924e8353f

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {r c k l : Nat}
    (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (subRows subCols : Fin l ↪o Fin k) :
    matrixMinor (A.submatrix rows cols) subRows subCols =
      matrixMinor A (subRows.comp rows) (subCols.comp cols) := by
  simp [matrixMinor, Matrix.submatrix_submatrix]
end ColomboGeneralK2.Odd
