-- Prove2me | solution 1 for ModPHammingCapacity.sumBoolVec_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:17:34.285177+00:00
-- url     : https://prove2.me/submissions/4a3de53a-d0ae-4a4a-b958-dcfa1c5e3c1d

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution : ∀ {n : Nat} (c : Int) (f : (Fin n → Bool) → Int),
    sumBoolVec (fun x => c * f x) = c * sumBoolVec f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
      simp only [sumBoolVec]
      rw [solution c, solution c, ← Int.mul_add]
