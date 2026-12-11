-- Prove2me | solution 2 for NevoPeevaHallEngine.finSum_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:55:51.7629+00:00
-- url     : https://prove2.me/submissions/a6076a54-e1e8-4724-a95e-9c037b230174

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (f g : Fin n → Int),
      (∀ i : Fin n, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Int.le_refl 0
  | k + 1, f, g, h => by
      simp only [finSum]
      exact Int.add_le_add
        (solution k
          (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (h ⟨k, Nat.lt_succ_self k⟩)
