-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:46:36.854049+00:00
-- url     : https://prove2.me/submissions/1c75433f-6933-42fd-a00d-df32038b940f

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P Q : Fin n → Bool)
    (h : ∀ x : Fin n, P x = Q x) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk = cardFinAux Q k hk := by
  intro k
  induction k with
  | zero => intro hk; simp [cardFinAux]
  | succ k ih =>
    intro hk
    simp only [cardFinAux]
    rw [ih, h]
