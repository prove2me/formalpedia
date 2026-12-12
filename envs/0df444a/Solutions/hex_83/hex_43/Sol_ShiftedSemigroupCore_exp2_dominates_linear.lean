-- Prove2me | solution 1 for ShiftedSemigroupCore.exp2_dominates_linear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:04:44.859181+00:00
-- url     : https://prove2.me/submissions/75435173-d293-4034-93b6-18e4c7872dc5

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
open ShiftedSemigroupCore
theorem solution : ∀ m : Nat, 4 ≤ m →
    2 * (m + 2) + 1 ≤ 2 ^ m ∧ m + 1 ≤ 2 ^ (m - 1) := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m-4, by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e1 : n + 4 - 1 = n + 3 := by omega
    have e2 : n + 1 + 4 - 1 = n + 4 := by omega
    rw [e1] at h2
    rw [e2, Nat.pow_succ (2) (n+4)]
    rw [Nat.pow_succ 2 (n+3)] at *
    have e3 : n + 4 = n + 3 + 1 := rfl
    rw [e3, Nat.pow_succ] at *
    omega
