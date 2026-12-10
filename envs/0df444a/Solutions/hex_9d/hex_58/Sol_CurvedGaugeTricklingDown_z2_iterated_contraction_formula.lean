-- Prove2me | solution 1 for CurvedGaugeTricklingDown.z2_iterated_contraction_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:08:54.798367+00:00
-- url     : https://prove2.me/submissions/6a524e73-b47e-4731-a96c-e8537ef2441d

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (p q : Int) (k : Nat) :
    z2Iter p q k = (p, q + (k : Int) * p) := by
  induction k with
  | zero => simp [z2Iter]
  | succ n ih =>
    simp only [z2Iter, ih]
    have hq : p + (q + (n : Int) * p) = q + ((n + 1 : Nat) : Int) * p := by grind
    rw [hq]
