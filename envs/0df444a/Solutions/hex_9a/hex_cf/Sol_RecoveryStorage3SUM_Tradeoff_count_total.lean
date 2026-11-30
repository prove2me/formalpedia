-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.count_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:40.84514+00:00
-- url     : https://prove2.me/submissions/5e5d1b0b-5745-492f-ac93-3e1aeeaff3b6

import Mathlib
set_option autoImplicit false
open Pointwise in
theorem solution (A B : Finset ℤ) :
    ∑ s ∈ A + B, ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card = A.card * B.card := by
  rw [← Finset.card_product]
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  rw [Finset.mem_coe, Finset.mem_product] at hx
  rw [Finset.mem_coe]
  exact Finset.add_mem_add hx.1 hx.2
