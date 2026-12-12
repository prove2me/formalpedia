-- Prove2me | solution 2 for WoodallGCD.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:48:19.172497+00:00
-- url     : https://prove2.me/submissions/d3ae527b-ede0-44b5-afbe-aa9b1c0a9218

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; omega
