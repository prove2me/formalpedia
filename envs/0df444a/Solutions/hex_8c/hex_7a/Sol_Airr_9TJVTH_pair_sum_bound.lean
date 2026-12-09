-- Prove2me | solution 1 for Airr_9TJVTH.pair_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:16:14.938314+00:00
-- url     : https://prove2.me/submissions/437cc192-bd6b-42b5-b62b-6bb474b402da

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Airr_9TJVTH

theorem solution (a : Nat) : ∀ xs : List Nat, 2 * (a * sumList xs) ≤ xs.length * (a * a) + sumSq xs := by
  intro xs
  induction xs with
  | nil => simp [sumList, sumSq]
  | cons x xs ih =>
    simp only [sumList, sumSq, List.length_cons]
    have h2 : 2 * (a * x) ≤ a * a + x * x := by nlinarith [sq_nonneg ((a : Int) - x)]
    nlinarith
