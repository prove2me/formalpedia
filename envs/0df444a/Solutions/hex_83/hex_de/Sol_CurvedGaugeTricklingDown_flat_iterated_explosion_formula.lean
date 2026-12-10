-- Prove2me | solution 1 for CurvedGaugeTricklingDown.flat_iterated_explosion_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:09:28.066583+00:00
-- url     : https://prove2.me/submissions/1ccdb617-bce0-4f63-934a-21676be2b650

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (p q : Int) (k : Nat) :
    flatIter p q k = (p, q - (k : Int) * p) := by
  induction k with
  | zero => simp [flatIter]
  | succ n ih =>
    simp only [flatIter, ih]
    have hq : q - (n : Int) * p - p = q - ((n + 1 : Nat) : Int) * p := by grind
    rw [hq]
