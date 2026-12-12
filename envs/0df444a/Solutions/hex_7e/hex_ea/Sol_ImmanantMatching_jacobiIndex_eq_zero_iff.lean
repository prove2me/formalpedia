-- Prove2me | solution 1 for ImmanantMatching.jacobiIndex_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:53:23.837829+00:00
-- url     : https://prove2.me/submissions/b3933211-d396-4a0e-9957-b964503547d1

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Nat) : jacobiIndex s = 0 ↔ s ≤ 3 := by
  cases s with
  | zero => simp [jacobiIndex]
  | succ s =>
    simp only [jacobiIndex]
    constructor
    · intro h
      by_contra hc
      have h3 : 3 ≤ s := by omega
      have : 6 ≤ s * (s - 1) := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
        simp only [show t + 3 - 1 = t + 2 by omega]
        nlinarith
      omega
    · intro h
      have : s ≤ 2 := by omega
      interval_cases s <;> simp
