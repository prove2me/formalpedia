-- Prove2me | solution 2 for ColomboGeneralK2.Odd.fineKnotVector_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:36.869867+00:00
-- url     : https://prove2.me/submissions/00178ec6-d92d-438e-a012-18925c7feed5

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
import Theorems.hex_84.hex_81.Thm_ColomboGeneralK2_Odd_insertList_mono
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono


set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    Monotone (fineKnotVector D x) := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  intro a b hab
  unfold fineKnotVector
  exact insertList_mono D.openKnot_mono (sampleInsertions x) (a := ⟨(a : Nat), by
    have hlen := sampleInsertions_length x
    omega⟩) (b := ⟨(b : Nat), by
    have hlen := sampleInsertions_length x
    omega⟩) (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab))
end ColomboGeneralK2.Odd
