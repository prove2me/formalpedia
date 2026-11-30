-- Prove2me | solution 1 for ColomboGeneralK2.Odd.eqCount_fineKnotVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:41.682117+00:00
-- url     : https://prove2.me/submissions/332aa192-2159-4a40-bb4d-6dbc5d6680a7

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
import Theorems.hex_4f.hex_0b.Thm_ColomboGeneralK2_Odd_eqCount_comp_finCast
import Theorems.hex_bc.hex_8e.Thm_ColomboGeneralK2_Odd_eqCount_insertList
import Theorems.hex_a5.hex_7f.Thm_ColomboGeneralK2_Odd_sampleInsertions_count_eq

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (r : Fin (2 * m)) :
    eqCount (fineKnotVector D x) (x r) = fineSampleEqCount D x r + (m - 1) := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  letI : NeZero (4 * m - 2 + (sampleInsertions x).length) := ⟨by have hm := D.hm; omega⟩
  letI : NeZero (4 * m - 2 + 2 * m * (m - 1)) := ⟨by have hm := D.hm; omega⟩
  unfold fineSampleEqCount fineKnotVector
  rw [eqCount_comp_finCast (insertList (sampleInsertions x) D.openKnot) (x r)
    (by rw [sampleInsertions_length x] : 4 * m - 2 + 2 * m * (m - 1) = 4 * m - 2 + (sampleInsertions x).length)]
  rw [eqCount_insertList D.openKnot (sampleInsertions x) (x r)]
  rw [sampleInsertions_count_eq x hx r]
end ColomboGeneralK2.Odd
