-- Prove2me | solution 1 for QuditBH.mul_two_mod_odd_inj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:20.788338+00:00
-- url     : https://prove2.me/submissions/317afea9-14fe-4202-8a8a-215bbe8216f4

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (r a b : Nat)
    (ha : a < 2 * r + 1) (hb : b < 2 * r + 1)
    (h : (2 * a) % (2 * r + 1) = (2 * b) % (2 * r + 1)) : a = b := by
  have key : ∀ x, x < 2*r+1 → (2*x % (2*r+1) = 2*x ∧ 2*x < 2*r+1) ∨ (2*x % (2*r+1) = 2*x - (2*r+1) ∧ 2*x ≥ 2*r+1) := by
    intro x hx
    by_cases h' : 2*x < 2*r+1
    · left; exact ⟨Nat.mod_eq_of_lt h', h'⟩
    · right; refine ⟨?_, by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases key a ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases key b hb with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
