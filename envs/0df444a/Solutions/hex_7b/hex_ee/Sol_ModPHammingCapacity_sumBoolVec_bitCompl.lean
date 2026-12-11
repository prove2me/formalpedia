-- Prove2me | solution 1 for ModPHammingCapacity.sumBoolVec_bitCompl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:19:10.440591+00:00
-- url     : https://prove2.me/submissions/afaf1371-f121-4db5-9906-85220d4a077e

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution : ∀ {n : Nat} (f : (Fin n → Bool) → Int),
    sumBoolVec (fun x => f (bitComplVec x)) = sumBoolVec f
  | 0, f => by
      simp only [sumBoolVec]
      congr 1; funext i; exact Fin.elim0 i
  | n + 1, f => by
      simp only [sumBoolVec]
      have h1 : (fun tail : Fin n → Bool => f (bitComplVec (finCons false tail))) =
                (fun tail : Fin n → Bool => f (finCons true (bitComplVec tail))) := by
        funext tail; congr 1; funext i
        cases i with
        | mk k hk =>
            cases k with
            | zero => rfl
            | succ k' => rfl
      have h2 : (fun tail : Fin n → Bool => f (bitComplVec (finCons true tail))) =
                (fun tail : Fin n → Bool => f (finCons false (bitComplVec tail))) := by
        funext tail; congr 1; funext i
        cases i with
        | mk k hk =>
            cases k with
            | zero => rfl
            | succ k' => rfl
      rw [h1, h2, solution (fun t => f (finCons true t)),
          solution (fun t => f (finCons false t)), Int.add_comm]
