-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:21:47.539523+00:00
-- url     : https://prove2.me/submissions/586f2666-d00b-4af8-a4ad-3b3024cd3e8a

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [Int.add_mul]
