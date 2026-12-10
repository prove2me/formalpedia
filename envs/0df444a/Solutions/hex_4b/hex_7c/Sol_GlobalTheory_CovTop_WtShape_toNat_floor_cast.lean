-- Prove2me | solution 1 for GlobalTheory.CovTop.WtShape.toNat_floor_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:41:49.306312+00:00
-- url     : https://prove2.me/submissions/662592cf-d4b5-4f7c-aa58-03598b54ae34

import Mathlib

theorem solution {x : ℚ} (h : ∃ z : ℤ, x = z) (h1 : 1 ≤ x) : ((⌊x⌋.toNat : ℕ) : ℚ) = x := by
  obtain ⟨z, rfl⟩ := h
  have hz : (0:ℤ) ≤ z := by
    have : (0:ℚ) ≤ z := by linarith
    exact_mod_cast this
  rw [Int.floor_intCast]
  have h2 : ((z.toNat : ℤ)) = z := Int.toNat_of_nonneg hz
  exact_mod_cast h2
