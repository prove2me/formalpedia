-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4GreedyGridPayments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:48:14.354092+00:00
-- url     : https://prove2.me/submissions/d0895a65-17b8-40ef-8260-9825e768a0fa

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
set_option autoImplicit false

/-- The greedy delayed cumulative record is implementable by funded
nonnegative payments, including the first payment at node zero. -/
theorem solution (A R : ℕ → ℝ) (hA : Monotone A) (h0 : 0 ≤ A 0) :
    let B : ℕ → ℝ := Nat.rec (max 0 (min (A 0) (R 0)))
      (fun k a => max a (min (A (k+1)) (R (k+1))))
    let d (k : ℕ) := B k - (if k = 0 then 0 else B (k-1))
    (∀ k, 0 ≤ d k ∧ d k ≤ max 0 (R k - (∑ i ∈ Finset.range k, d i))) ∧
    ∀ k, (∑ i ∈ Finset.range (k+1), d i) = B k ∧ B k ≤ A k := by
  dsimp only
  let B : ℕ → ℝ := Nat.rec (max 0 (min (A 0) (R 0)))
    (fun k a => max a (min (A (k+1)) (R (k+1))))
  let d (k : ℕ) := B k - (if k = 0 then 0 else B (k-1))
  have hB (k : ℕ) : B k ≤ A k := by
    induction k with
    | zero => exact max_le h0 (min_le_left _ _)
    | succ k ih => exact max_le (ih.trans (hA k.le_succ)) (min_le_left _ _)
  have hSum (k : ℕ) : (∑ i ∈ Finset.range (k+1), d i) = B k := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [d,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      abel
  refine ⟨?_,fun k => ⟨hSum k,hB k⟩⟩
  intro k
  cases k with
  | zero =>
    simpa [d,B] using
      (show 0 ≤ max 0 (min (A 0) (R 0)) ∧ max 0 (min (A 0) (R 0)) ≤ max 0 (R 0) from
        ⟨le_max_left _ _,max_le (le_max_left _ _) ((min_le_right _ _).trans (le_max_right _ _))⟩)
  | succ k =>
    rw [hSum k]
    simp only [d,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    change 0 ≤ max (B k) (min (A (k+1)) (R (k+1)))-B k ∧
      max (B k) (min (A (k+1)) (R (k+1)))-B k ≤ max 0 (R (k+1)-B k)
    constructor
    · exact sub_nonneg.mpr (le_max_left _ _)
    · apply (sub_le_iff_le_add).2
      apply max_le
      · have h := le_max_left (0:ℝ) (R (k+1)-B k)
        linarith
      · have h := le_max_right (0:ℝ) (R (k+1)-B k)
        have h' := min_le_right (A (k+1)) (R (k+1))
        linarith
