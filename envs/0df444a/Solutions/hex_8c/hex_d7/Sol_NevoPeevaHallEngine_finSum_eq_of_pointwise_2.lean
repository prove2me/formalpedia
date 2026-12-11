-- Prove2me | solution 2 for NevoPeevaHallEngine.finSum_eq_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:56:08.49786+00:00
-- url     : https://prove2.me/submissions/856a4f20-3a86-4aba-ad74-6a2670b0b010

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (f g : Fin n → Int),
      (∀ i : Fin n, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      simp only [finSum]
      rw [solution k _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]
