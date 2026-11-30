-- Prove2me | solution 1 for gap_semiprime_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:13.363967+00:00
-- url     : https://prove2.me/submissions/a2c936fa-9195-4ca3-92bf-660b28c88544

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k)
    (h : IsGapSemiprime k n) : n % 4 = 1 ↔ k % 4 = 0 := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  have hpe : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hq
      have hk2 : (2 + k) % 2 = 0 := by omega
      rcases hq.eq_two_or_odd with h2' | hodd'
      · omega
      · omega
    · exact hodd
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hk4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases hp4 with hp4 | hp4 <;> rcases hk4 with hk4 | hk4
  · have hsum : (p + k) % 4 = 1 := by omega
    rw [Nat.mul_mod, hp4, hsum, hk4]
    decide
  · have hsum : (p + k) % 4 = 3 := by omega
    rw [Nat.mul_mod, hp4, hsum, hk4]
    decide
  · have hsum : (p + k) % 4 = 3 := by omega
    rw [Nat.mul_mod, hp4, hsum, hk4]
    decide
  · have hsum : (p + k) % 4 = 1 := by omega
    rw [Nat.mul_mod, hp4, hsum, hk4]
    decide

/-! # Family B: cousin semiprimes, gap 4 (B1–B23) -/
