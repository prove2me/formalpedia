-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.stops_by_round_d
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:10.77842+00:00
-- url     : https://prove2.me/submissions/873e49aa-5fac-46a8-9ff2-1ab79f38b51c

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (n d R : ℕ) (hd : 1 ≤ d) (u : ℕ → ℕ)
    (htotal : (range R).sum u ≤ n - 1)
    (hfail : ∀ i < R, i < d → n / d + 1 ≤ u i) : R < d := by
  by_contra h
  push Not at h
  have h1 : (range d).sum (fun _ => n / d + 1) ≤ (range d).sum u :=
    sum_le_sum fun i hi => hfail i (by have := mem_range.mp hi; omega) (mem_range.mp hi)
  have h2 : (range d).sum u ≤ (range R).sum u :=
    sum_le_sum_of_subset (range_subset_range.mpr h)
  simp only [sum_const, card_range, smul_eq_mul] at h1
  have h3 : n < d * (n / d + 1) := by
    have := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
    rw [mul_comm] at this; nlinarith
  omega
