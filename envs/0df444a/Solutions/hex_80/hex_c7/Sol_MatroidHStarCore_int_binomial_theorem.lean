-- Prove2me | solution 1 for MatroidHStarCore.int_binomial_theorem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:36:09.32497+00:00
-- url     : https://prove2.me/submissions/69a4b5bd-7596-4ca0-97ea-ccbc3f18c683

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem sumRange_eq' (m : Nat) (f : Nat → Int) : sumRange m f = ∑ x ∈ Finset.range m, f x := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih, Finset.sum_range_succ]

theorem binom_eq (n k : Nat) : binom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]

theorem solution (m : Nat) (x y : Int) :
    (x + y) ^ m = sumRange (m + 1) (fun r => (binom m r : Int) * x ^ r * y ^ (m - r)) := by
  rw [sumRange_eq', add_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [binom_eq]
  push_cast
  ring
