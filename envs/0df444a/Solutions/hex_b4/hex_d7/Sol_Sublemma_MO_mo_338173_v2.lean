-- Prove2me | solution 1 for Sublemma.MO.mo_338173_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:48.736299+00:00
-- url     : https://prove2.me/submissions/b54173f6-5fc2-482b-831c-a4d81bfc291e

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_a7.hex_ad.Def_Sublemma_Defs_mo_338173

set_option autoImplicit false

open Sublemma.Defs.mo_338173

private theorem aux (x y z : ℤ) : ∀ k : ℕ,
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) k = x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) ∧
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (k + 1) = x ^ (k + 2) + y ^ (k + 2) + z ^ (k + 2) ∧
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (k + 2) = x ^ (k + 3) + y ^ (k + 3) + z ^ (k + 3) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [P]
    · simp [P]; ring
    · simp [P]; ring
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    show P (x + y + z) (x * y + x * z + y * z) (x * y * z) (k + 3) = _
    rw [P, h2, h1, h0]
    ring

theorem solution : ∀ x y z : ℤ, ∀ n : ℕ, 1 ≤ n →
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (n - 1) = x ^ n + y ^ n + z ^ n := by
  intro x y z n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa using (aux x y z k).1
