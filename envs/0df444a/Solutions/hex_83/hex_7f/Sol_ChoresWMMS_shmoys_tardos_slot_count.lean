-- Prove2me | solution 1 for ChoresWMMS.shmoys_tardos_slot_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:35:31.993504+00:00
-- url     : https://prove2.me/submissions/20b897b2-8603-4ff2-9c1d-a99e4981b35c

import Mathlib

open Finset

theorem solution {n m : ℕ} (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hx1 : ∀ j, ∑ i, x i j = 1) :
    m ≤ ∑ i, ⌈∑ j, x i j⌉₊ ∧ ∑ i, ⌈∑ j, x i j⌉₊ ≤ m + n := by
  have htot : ∑ i, ∑ j, x i j = m := by
    rw [Finset.sum_comm]; simp [hx1]
  have hr0 : ∀ i, 0 ≤ ∑ j, x i j := fun i => Finset.sum_nonneg fun j _ => hx0 i j
  constructor
  · have h : (m : ℝ) ≤ ((∑ i, ⌈∑ j, x i j⌉₊ : ℕ) : ℝ) := by
      push_cast
      rw [← htot]
      exact Finset.sum_le_sum fun i _ => Nat.le_ceil _
    exact_mod_cast h
  · have h : ((∑ i, ⌈∑ j, x i j⌉₊ : ℕ) : ℝ) < (m : ℝ) + n + 1 := by
      push_cast
      calc ∑ i, (⌈∑ j, x i j⌉₊ : ℝ) ≤ ∑ i, ((∑ j, x i j) + 1) :=
            Finset.sum_le_sum fun i _ => le_of_lt (Nat.ceil_lt_add_one (hr0 i))
        _ = m + n := by rw [Finset.sum_add_distrib, htot]; simp
        _ < m + n + 1 := by linarith
    have : ∑ i, ⌈∑ j, x i j⌉₊ < m + n + 1 := by exact_mod_cast h
    omega
