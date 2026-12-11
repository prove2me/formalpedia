-- Prove2me | solution 2 for HeisenbergSU3Chasms.kd_two_state_ando_bochner_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:06:53.879495+00:00
-- url     : https://prove2.me/submissions/77d9295d-d4fd-40f0-9bb5-77bf7145010d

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

theorem solution (m : Nat) (N R : Nat → Rat)
    (hR : ∀ b, b < m → 0 ≤ R b) :
    let d : Rat := (m : Rat) + 1
    let A : Rat := sumN m N / 2
    let swapSum : Rat := sumN m (fun b => N (m - 1 - b) - N b)
    let interSum : Rat := sumN m (fun b => R b - (d - 2) * N b)
    let B_lower : Rat := (swapSum + interSum) / 4 + d * A
    swapSum = 0 ∧
    B_lower - ((d + 2) / 2) * A = sumN m R / 4 ∧
    0 ≤ B_lower - ((d + 2) / 2) * A := by
  intro d A swapSum interSum B_lower
  have hs : swapSum = 0 := by
    simp only [swapSum, sumN_eq_range]
    rw [Finset.sum_sub_distrib, Finset.sum_range_reflect (fun j => N j) m]
    simp
  have hi : interSum = sumN m R - (d - 2) * sumN m N := by
    simp only [interSum, sumN_eq_range]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : B_lower - ((d + 2) / 2) * A = sumN m R / 4 := by
    simp only [B_lower, A]
    rw [hs, hi]
    ring
  refine ⟨hs, h2, ?_⟩
  rw [h2]
  have : 0 ≤ sumN m R := by
    rw [sumN_eq_range]
    exact Finset.sum_nonneg fun i hi => hR i (Finset.mem_range.mp hi)
  linarith
