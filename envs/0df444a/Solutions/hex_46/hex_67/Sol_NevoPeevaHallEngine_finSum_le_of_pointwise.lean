-- Prove2me | solution 1 for NevoPeevaHallEngine.finSum_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:51:59.950325+00:00
-- url     : https://prove2.me/submissions/7682f75a-4d54-4d36-b38b-693703d74cbd

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (f g : Fin n → Int),
      (∀ i : Fin n, f i ≤ g i) → finSum n f ≤ finSum n g := by
  intro n
  induction n with
  | zero => intro f g h; simp [finSum]
  | succ k ih =>
    intro f g h
    simp only [finSum]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega
