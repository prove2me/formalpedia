-- Prove2me | solution 1 for PrimeEndings.Wheel30.survivors_count
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:53:29.995846+00:00
-- url     : https://prove2.me/submissions/34b57dab-1c4d-42aa-a8c3-a78a33c26dde

import Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
import Mathlib

open PrimeEndings.Wheel30

theorem aux_survivors_count (m : ℕ) : Nat.count survives (30 * m) = 8 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 30 * (m + 1) = 30 * m + 30 by ring, Nat.count_add, ih]
    have h8 : Nat.count (fun k ↦ survives (30 * m + k)) 30 = 8 := by
      rw [Nat.count_eq_card_filter_range,
        Finset.filter_congr (q := survives) (fun k _ ↦ by unfold survives; omega)]
      decide
    rw [h8]
    ring

theorem solution (m : ℕ) : Nat.count survives (30 * m) = 8 * m :=
  aux_survivors_count m
