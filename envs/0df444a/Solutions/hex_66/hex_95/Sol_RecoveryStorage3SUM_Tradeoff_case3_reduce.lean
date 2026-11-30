-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.case3_reduce
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:08:11.672335+00:00
-- url     : https://prove2.me/submissions/693d53fa-1d21-405d-824e-4bf11bf90d23

import Mathlib
set_option autoImplicit false
theorem solution (p a b b' : ℤ) :
    ((a + b) % p = (a + b') % p ∧ a + b ≠ a + b') ↔ (b % p = b' % p ∧ b ≠ b') := by
  have h1 : (a + b) % p = (a + b') % p ↔ b % p = b' % p := by
    constructor
    · intro h
      have : a + b ≡ a + b' [ZMOD p] := h
      exact Int.ModEq.add_left_cancel' a this
    · intro h
      have : b ≡ b' [ZMOD p] := h
      exact this.add_left a
  rw [h1]
  constructor
  · rintro ⟨h, hne⟩; exact ⟨h, fun e => hne (by rw [e])⟩
  · rintro ⟨h, hne⟩; exact ⟨h, fun e => hne (by linarith)⟩
