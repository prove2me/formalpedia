-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_eq_zero_of_not_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:42.986751+00:00
-- url     : https://prove2.me/submissions/eef1d042-763f-4b59-8d22-4a043a015655

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_fd.hex_99.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_diagonal_outside

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c k : Nat} {M : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport M)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (h : ¬ DiagonalSupported S rows cols) :
    matrixMinor M rows cols = 0 := by
  obtain ⟨t, ht⟩ := Classical.not_forall.mp h
  rw [not_and_or] at ht
  apply matrixMinor_eq_zero_of_diagonal_outside S rows cols t
  rcases ht with hhigh | hlow
  · exact Or.inl (lt_of_not_ge hhigh)
  · exact Or.inr (lt_of_not_ge hlow)
end ColomboGeneralK2.Odd
