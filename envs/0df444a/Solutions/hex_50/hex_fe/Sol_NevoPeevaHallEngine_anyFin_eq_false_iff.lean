-- Prove2me | solution 1 for NevoPeevaHallEngine.anyFin_eq_false_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:53:32.465202+00:00
-- url     : https://prove2.me/submissions/8d0d3ad1-0d43-475d-b1d3-62c3b3b97876

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (n : Nat) (p : Fin n → Bool) :
    anyFin n p = false ↔ ∀ i : Fin n, p i = false := by
  induction n with
  | zero => simp [anyFin]
  | succ k ih =>
    simp only [anyFin, Bool.or_eq_false_iff]
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hk : i.val = k
      · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hk
        subst this; exact h1
      · exact h2 ⟨i.val, by omega⟩
    · intro h; exact ⟨h _, fun i => h _⟩
