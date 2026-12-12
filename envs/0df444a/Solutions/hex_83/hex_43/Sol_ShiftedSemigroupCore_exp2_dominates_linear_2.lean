-- Prove2me | solution 2 for ShiftedSemigroupCore.exp2_dominates_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:05:58.832514+00:00
-- url     : https://prove2.me/submissions/8648518b-d2be-4caa-a08a-429931e235d9

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution : ∀ m : Nat, 4 ≤ m →
    2 * (m + 2) + 1 ≤ 2 ^ m ∧ m + 1 ≤ 2 ^ (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have hk4 : 4 ≤ k := by omega
      rcases ih hk4 with ⟨h1, h2⟩
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have hstep : 2 ^ ((k - 1) + 1) = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at hstep
        omega
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      omega
