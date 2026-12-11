-- Prove2me | solution 1 for ModPHammingCapacity.sumBoolVec_mod_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:19:13.845143+00:00
-- url     : https://prove2.me/submissions/4c2e3f11-d38b-4de2-8c20-5940577cf5f8

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution {p : Nat} : ∀ {n : Nat} (f g : (Fin n → Bool) → Int),
    (∀ x, f x % (p : Int) = g x % (p : Int)) →
    sumBoolVec f % (p : Int) = sumBoolVec g % (p : Int) := by
  intro n; induction n with
  | zero => intro f g h; simpa [sumBoolVec] using h _
  | succ n ih =>
    intro f g h; simp only [sumBoolVec]
    rw [Int.add_emod, ih (fun t => f (finCons false t)) (fun t => g (finCons false t)) (fun x => h _),
      ih (fun t => f (finCons true t)) (fun t => g (finCons true t)) (fun x => h _), ← Int.add_emod]
