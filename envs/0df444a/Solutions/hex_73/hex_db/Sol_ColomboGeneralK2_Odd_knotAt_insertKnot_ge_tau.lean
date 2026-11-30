-- Prove2me | solution 1 for ColomboGeneralK2.Odd.knotAt_insertKnot_ge_tau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:44.543277+00:00
-- url     : https://prove2.me/submissions/9c2b58e9-408e-4b73-a064-419fb1b86af2

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hj : insertPos K τ ≤ j) (hjle : j ≤ n) :
    τ ≤ knotAt (insertKnot K τ) j := by
  by_cases hje : j = insertPos K τ
  · rw [hje, knotAt_insertKnot_eq]
  · have hjgt : insertPos K τ < j := by omega
    rw [knotAt_insertKnot_gt K τ hjgt hjle]
    have hj1 : j - 1 < n := by omega
    rw [knotAt_lt K (j - 1) hj1]
    have : insertPos K τ ≤ j - 1 := by omega
    exact insertPos_ge_of_le hK τ (i := ⟨j - 1, hj1⟩) this
end ColomboGeneralK2.Odd
