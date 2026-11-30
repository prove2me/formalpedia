-- Prove2me | solution 1 for ColomboGeneralK2.Odd.isTotallyNonnegative_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:11.587044+00:00
-- url     : https://prove2.me/submissions/38e3b7b6-edcf-4a3c-bc6f-e892c950c466

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {r c r' c' : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (f : Fin r' ↪o Fin r) (g : Fin c' ↪o Fin c) (hA : IsTotallyNonnegative A) :
    IsTotallyNonnegative (A.submatrix f g) := by
  intro k rows cols
  unfold matrixMinor
  rw [Matrix.submatrix_submatrix]
  exact hA k (rows.comp f) (cols.comp g)
end ColomboGeneralK2.Odd
