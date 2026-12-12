-- Prove2me | solution 2 for WoodallGCD.sumFin_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:48:35.822618+00:00
-- url     : https://prove2.me/submissions/d5ba22d6-4bb3-409f-98a4-908bac783c6e

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]
