-- Prove2me | solution 1 for ParityEntropyCodeV3.sumRange_split_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:55:40.226931+00:00
-- url     : https://prove2.me/submissions/36671e64-a289-4547-a3f9-36959949792f

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n : Nat) (f : Nat -> Int) :
    sumRange (2 ^ (n + 1)) f =
      sumRange (2 ^ n) f + sumRange (2 ^ n) (fun x => f (x + 2 ^ n)) := by
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [Nat.pow_succ]; omega
  rw [h2]
  suffices ∀ k, sumRange (2 ^ n + k) f = sumRange (2 ^ n) f + sumRange k (fun x => f (x + 2 ^ n)) by
    exact this (2 ^ n)
  intro k
  induction k with
  | zero => simp [sumRange]
  | succ j ih =>
    have hadd : 2 ^ n + (j + 1) = (2 ^ n + j) + 1 := by omega
    rw [hadd, sumRange, ih, sumRange]
    have hcomm : j + 2 ^ n = 2 ^ n + j := by omega
    rw [hcomm]; omega
