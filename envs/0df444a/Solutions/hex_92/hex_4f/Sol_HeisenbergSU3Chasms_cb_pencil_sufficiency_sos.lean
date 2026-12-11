-- Prove2me | solution 1 for HeisenbergSU3Chasms.cb_pencil_sufficiency_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:06:05.461944+00:00
-- url     : https://prove2.me/submissions/0f2cc83d-6633-4de3-8d8e-8a28e66d98e2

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

theorem solution (N Q_rank R_anc : Nat)
    (L : Nat → Nat → Rat) (v : Nat → Nat → Rat) :
    let lhs := sumN R_anc (fun r => sumN N (fun a => sumN N (fun b =>
                  sumN Q_rank (fun q => L q a * L q b) * v a r * v b r)))
    let rhs := sumN R_anc (fun r => sumN Q_rank (fun q =>
                  let s := sumN N (fun a => L q a * v a r)
                  s * s))
    lhs = rhs ∧ 0 ≤ lhs := by
  intro lhs rhs
  have h : lhs = rhs := by
    simp only [lhs, rhs, sumN_eq_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : ∀ a b : Nat, (∑ q ∈ Finset.range Q_rank, L q a * L q b) * v a r * v b r
        = ∑ q ∈ Finset.range Q_rank, L q a * v a r * (L q b * v b r) := by
      intro a b
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [e1]
    have e2 : ∀ a : Nat, ∑ b ∈ Finset.range N, ∑ q ∈ Finset.range Q_rank, L q a * v a r * (L q b * v b r)
        = ∑ q ∈ Finset.range Q_rank, ∑ b ∈ Finset.range N, L q a * v a r * (L q b * v b r) :=
      fun a => Finset.sum_comm
    simp_rw [e2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul_sum]
  refine ⟨h, ?_⟩
  rw [h]
  simp only [rhs, sumN_eq_range]
  exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun q _ => mul_self_nonneg _
