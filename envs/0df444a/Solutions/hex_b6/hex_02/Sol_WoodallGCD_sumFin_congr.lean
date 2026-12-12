-- Prove2me | solution 1 for WoodallGCD.sumFin_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:47:21.740983+00:00
-- url     : https://prove2.me/submissions/714d2a4c-79b6-4a68-a706-99d853b0cb81

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]
