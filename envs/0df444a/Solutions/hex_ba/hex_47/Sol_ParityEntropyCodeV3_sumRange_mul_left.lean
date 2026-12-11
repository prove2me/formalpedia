-- Prove2me | solution 1 for ParityEntropyCodeV3.sumRange_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:55:06.623622+00:00
-- url     : https://prove2.me/submissions/2a554f4f-9db2-4958-9f4d-8ab73fa36254

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (m : Nat) (c : Int) (f : Nat -> Int) :
    sumRange m (fun x => c * f x) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange, ih]
    rw [Int.mul_add]
