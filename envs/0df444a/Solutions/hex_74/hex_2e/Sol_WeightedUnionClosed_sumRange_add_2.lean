-- Prove2me | solution 2 for WeightedUnionClosed.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:44:01.80091+00:00
-- url     : https://prove2.me/submissions/62a6584a-f329-4c25-a703-acd8c40a1a29

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (f g : Nat → Nat) (m : Nat) :
    sumRange (fun i => f i + g i) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega
