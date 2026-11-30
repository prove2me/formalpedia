-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_ge_of_le
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:24.703554+00:00
-- url     : https://prove2.me/submissions/c5a08961-1cc8-4745-a5c9-dec6f6729634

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
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {i : Fin n} (hi : insertPos K τ ≤ (i : Nat)) : τ ≤ K i := by
  by_contra hnot
  have hlt : K i < τ := lt_of_not_ge hnot
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n => K j < τ) := by
    intro j hj
    rw [Finset.mem_Iic, Fin.le_def] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hK hj) hlt⟩
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  change _ ≤ insertPos K τ at hcard
  omega
