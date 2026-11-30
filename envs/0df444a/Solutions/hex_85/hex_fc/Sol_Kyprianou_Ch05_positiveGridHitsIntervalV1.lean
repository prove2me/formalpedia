-- Prove2me | solution 1 for Kyprianou.Ch05.positiveGridHitsIntervalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:44.335355+00:00
-- url     : https://prove2.me/submissions/e669cd4a-89c4-456c-9f52-41bb987066f7

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- A sufficiently fine positive grid crosses an interior interval. -/
theorem solution
    (a b r : ℝ) (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hmesh : r < b - a)
    (k : ℕ) (hk : b ≤ (k : ℝ) * r) :
    ∃ j : ℕ, 0 < j ∧ j < k ∧ a < (j : ℝ) * r ∧ (j : ℝ) * r < b := by
  let j := ⌊a / r⌋₊ + 1
  have hj : 0 < j := by omega
  have hlow : a / r < (j : ℝ) := by
    simpa [j] using Nat.lt_floor_add_one (a / r)
  have hleft : a < (j : ℝ) * r := (div_lt_iff₀ hr).mp hlow
  have hu := Nat.floor_le (div_nonneg ha.le hr.le)
  have hjle : (j : ℝ) ≤ a / r + 1 := by
    dsimp [j]
    push_cast
    linarith
  have hjmul := mul_le_mul_of_nonneg_right hjle hr.le
  rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hjmul
  have hright : (j : ℝ) * r < b := by linarith
  have hjk : j < k := by
    by_contra hn
    have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_gt hn)
    exact (not_lt_of_ge (hk.trans (mul_le_mul_of_nonneg_right hkj hr.le))) hright
  exact ⟨j, hj, hjk, hleft, hright⟩

