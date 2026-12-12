-- Prove2me | solution 2 for OV82.binom_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:43:14.494162+00:00
-- url     : https://prove2.me/submissions/3992686f-120b-4370-b26f-3e4aa9aa404b

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82


theorem binom_eq_choose (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k with
    | zero => simp [binom]
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]

theorem solution (n m k : Nat) :
    binom (n + m) k = sumRangeNat (fun j => binom n j * binom m (k - j)) k := by
  have key : ∀ N, sumRangeNat (fun j => binom n j * binom m (k - j)) N
      = ∑ j ∈ Finset.range (N+1), n.choose j * m.choose (k - j) := by
    intro N
    induction N with
    | zero => simp [sumRangeNat, binom_eq_choose]
    | succ N ih => rw [sumRangeNat, ih, Finset.sum_range_succ _ (N+1), binom_eq_choose, binom_eq_choose]
  rw [key, binom_eq_choose, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
