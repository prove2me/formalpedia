-- Prove2me | solution 1 for WeightedUnionClosed.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:40:16.023422+00:00
-- url     : https://prove2.me/submissions/b8f476b4-9000-423b-aa33-8952c3ca2565

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (f g : Nat → Nat) (m : Nat) :
    sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show sumRange (fun i => f i + g i) k + (f k + g k) = (sumRange f k + f k) + (sumRange g k + g k)
    rw [ih]; omega
