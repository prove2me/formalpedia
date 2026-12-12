-- Prove2me | solution 1 for WoodallGCD.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:47:35.162032+00:00
-- url     : https://prove2.me/submissions/5a452ee0-2c83-4291-a564-2a9507e104e4

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin]; rw [ih]; omega
