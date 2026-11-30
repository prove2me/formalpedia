-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.optimal_side_size_and_entry_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:52.594402+00:00
-- url     : https://prove2.me/submissions/fe7e55e7-0a79-43ff-82f1-ad89b2f83fb8

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (d h : ℕ) (hd : 3 ≤ d) (w : ℕ → ℕ) (hw : ∀ i, w i ≤ d) :
    let k : ℕ := 2 * d
    let L : ℕ := 4 * d
    -- X, per copy: the seed x with its d - 3 leaves, and each block W_i with its d - w_i leaves;
    -- over the k copies, |X| = 2d((h + 1)d - 2)
    k * ((1 + (d - 3)) + ((range h).sum fun i => w i + (d - w i))) = 2 * d * ((h + 1) * d - 2) ∧
    -- only the k arcs q → x, of capacity two, enter X: f(X) = 2k = L
    k * 2 = L ∧
    -- τ = L / (4d) = 1, and the 2d(h + 1) guide entries into X are (h + 1)/2 times f(X)/τ
    ((L : ℚ) / (4 * d) = 1) ∧
    ((2 * d * (h + 1) : ℕ) : ℚ) / ((L : ℚ) / ((L : ℚ) / (4 * d))) = ((h : ℚ) + 1) / 2 := by
  intro k L
  have hsum : ((range h).sum fun i => w i + (d - w i)) = h * d := by
    rw [Finset.sum_congr rfl (fun i _ => Nat.add_sub_cancel' (hw i))]
    simp
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  refine ⟨?_, by simp only [k, L]; ring, ?_, ?_⟩
  · rw [hsum]
    simp only [k]
    have : 1 + (d - 3) + h * d = (h + 1) * d - 2 := by
      have : (h + 1) * d = h * d + d := by ring
      omega
    rw [this]
  · simp only [L]; push_cast; field_simp
  · simp only [L]; push_cast; field_simp; ring
