-- Prove2me | solution 1 for BuenoPerez2026.disc_not_square
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:04:20.807808+00:00
-- url     : https://prove2.me/submissions/ea1486fd-4170-4c70-8765-fdd903a04820

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    (n - 2) ^ 2 < (n - 2) ^ 2 + 4 ∧ (n - 2) ^ 2 + 4 < (n - 1) ^ 2 ∧
      ¬IsSquare ((n - 2) ^ 2 + 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  simp only [show m+2-2 = m by omega, show m+2-1 = m+1 by omega]
  refine ⟨by omega, by nlinarith, ?_⟩
  rintro ⟨r, hr⟩
  have h1 : m < r := by
    by_contra h; push Not at h; nlinarith [Nat.mul_le_mul h h]
  have h2 : r < m+1 := by
    by_contra h; push Not at h; nlinarith [Nat.mul_le_mul h h]
  omega


