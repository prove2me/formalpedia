-- Prove2me | solution 1 for ColomboGeneralK2.Odd.knotAt_insertKnot_lt_tau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:36.992618+00:00
-- url     : https://prove2.me/submissions/941397ba-6714-4ea4-ba65-100a0a7b3ce9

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
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hj : j < insertPos K τ) :
    knotAt (insertKnot K τ) j < τ := by
  rw [knotAt_insertKnot_lt K τ hj]
  have hjn : j < n := lt_of_lt_of_le hj (insertPos_le K τ)
  rw [knotAt_lt K j hjn]
  exact insertPos_lt_of_lt hK τ (i := ⟨j, hjn⟩) hj
end ColomboGeneralK2.Odd
