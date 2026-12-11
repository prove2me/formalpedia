-- Prove2me | solution 2 for ModPHammingCapacity.sumBoolVec_mod_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:19:21.840627+00:00
-- url     : https://prove2.me/submissions/004827f4-10ea-4e03-b154-fbe3ef632364

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution {p : Nat} : ∀ {n : Nat} (f g : (Fin n → Bool) → Int),
    (∀ x, f x % (p : Int) = g x % (p : Int)) →
    sumBoolVec f % (p : Int) = sumBoolVec g % (p : Int)
  | 0, _, _, hfg => hfg (fun i => Fin.elim0 i)
  | _ + 1, f, g, hfg => by
      simp only [sumBoolVec]
      rw [Int.add_emod, solution _ _ (fun t => hfg (finCons false t)),
          solution _ _ (fun t => hfg (finCons true t)), ← Int.add_emod]
