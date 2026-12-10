-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_zero_of_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:47:55.587975+00:00
-- url     : https://prove2.me/submissions/74909590-5706-4a13-bcb1-5ddd35551f6e

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool)
    (h : ∀ x : Fin n, P x = false) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk = 0 := by
  intro k
  induction k with
  | zero => intro hk; simp [cardFinAux]
  | succ k ih =>
    intro hk
    simp only [cardFinAux]
    rw [ih, h]; rfl
