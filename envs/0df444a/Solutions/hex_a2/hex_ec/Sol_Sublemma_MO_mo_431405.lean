-- Prove2me | solution 1 for Sublemma.MO.mo_431405
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:42.121022+00:00
-- url     : https://prove2.me/submissions/3650e98e-591e-4442-bc6f-ecbd0e33fad8

import Mathlib

set_option autoImplicit false

theorem solution :
    ((3 : ℚ) ^ 2 - (2 : ℚ) ^ 3 = 1 ∧ (-3 : ℚ) ^ 2 - (2 : ℚ) ^ 3 = 1) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → (1 : ℚ) ^ a - (0 : ℚ) ^ b = 1) ∧
    (∀ a b : ℕ, 1 < a → 1 < b → Odd b → (0 : ℚ) ^ a - (-1 : ℚ) ^ b = 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b ha hb
    rw [one_pow, zero_pow (by omega)]
    norm_num
  · intro a b ha hb hodd
    rw [zero_pow (by omega), hodd.neg_one_pow]
    norm_num
