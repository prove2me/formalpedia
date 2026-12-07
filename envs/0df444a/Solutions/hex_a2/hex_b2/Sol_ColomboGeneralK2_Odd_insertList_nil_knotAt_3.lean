-- Prove2me | solution 3 for ColomboGeneralK2.Odd.insertList_nil_knotAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:09.297664+00:00
-- url     : https://prove2.me/submissions/4ef44238-b60b-49f0-887d-a4cbf8669b4a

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
theorem solution {n : Nat} [NeZero n] (K : Fin n → ℝ) :
    knotAt (insertList [] K) = knotAt K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
