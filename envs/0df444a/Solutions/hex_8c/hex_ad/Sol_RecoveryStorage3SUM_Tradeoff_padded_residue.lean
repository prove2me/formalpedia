-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.padded_residue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:44:27.107655+00:00
-- url     : https://prove2.me/submissions/2b638237-094c-4cb4-8b6e-288e5824c9e7

import Mathlib

set_option autoImplicit false

theorem solution (p N : ℕ) (hp : 0 < p) (e : ℕ → ℤ × ℤ) (Cstar : Finset ℤ) (x r : ℕ) (hr : r < p) :
    (if x < N ∧ (e x).1 + (e x).2 ∉ Cstar then ((e x).1 + (e x).2) % (p : ℤ) else ((p + x % p : ℕ) : ℤ))
        = (r : ℤ) ↔
      x < N ∧ (e x).1 + (e x).2 ∉ Cstar ∧ ((e x).1 + (e x).2) % (p : ℤ) = r := by
  split_ifs with h
  · exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · constructor
    · intro h'
      exfalso
      have : (p : ℤ) ≤ ((p + x % p : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_right p _
      omega
    · rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ h
