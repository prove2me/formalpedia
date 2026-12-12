-- Prove2me | solution 1 for MatroidHStarCore.i3_step_k4_lower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:37:33.586904+00:00
-- url     : https://prove2.me/submissions/abeff7a3-7111-43fb-9971-f15ce695e1d3

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (hn : 59 ≤ n) :
    3 * (n + 1) ^ 2 < 5 * n ^ 2 ∧ (n + 1) ^ 2 < 2 * (n - 2) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 59 := ⟨n - 59, by omega⟩
  have : m + 59 - 2 = m + 57 := by omega
  rw [this]
  constructor <;> nlinarith [Nat.zero_le m]
