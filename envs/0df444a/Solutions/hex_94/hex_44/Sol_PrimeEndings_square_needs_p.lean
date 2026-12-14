-- Prove2me | solution 1 for PrimeEndings.square_needs_p
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T06:06:50.344436+00:00
-- url     : https://prove2.me/submissions/b8f347c1-d2a5-46ae-b18a-12e27161e5d5

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib
set_option autoImplicit false

open PrimeEndings

namespace PrimeEndings

theorem square_needs_p_core (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p * p) : q = p := by
  have h1 : q ∣ p := by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1 <;> exact h1
  rcases hp.eq_one_or_self_of_dvd q h1 with h2 | h2
  · exact absurd h2 hq.one_lt.ne'
  · exact h2

end PrimeEndings

open PrimeEndings in
theorem solution (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p * p) : q = p := by
  first
  | exact PrimeEndings.square_needs_p_core p q hp hq h
