-- Prove2me | solution 1 for HeisenbergSU3Chasms.cb_pencil_bell_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:06:04.592258+00:00
-- url     : https://prove2.me/submissions/56945723-dfe0-4374-a335-c11bc92116b5

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open HeisenbergSU3Chasms

theorem sumN_eq_range (n : Nat) (f : Nat → Rat) :
    sumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Finset.sum_range_succ]

theorem solution (d : Nat) (phi : Nat → Nat → Rat) (a j : Nat) (hj : j < d) :
    let kronecker : Nat → Nat → Rat := fun i k => if i = k then 1 else 0
    sumN d (fun k => kronecker j k * phi a k) = phi a j := by
  intro kronecker
  rw [sumN_eq_range]
  simp [kronecker, Finset.sum_ite_eq, hj]
