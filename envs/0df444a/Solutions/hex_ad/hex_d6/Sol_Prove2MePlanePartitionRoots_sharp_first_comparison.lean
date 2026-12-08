-- Prove2me | solution 1 for Prove2MePlanePartitionRoots.sharp_first_comparison
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:11:55.180152+00:00
-- url     : https://prove2.me/submissions/2ef7e924-043d-45e2-9d51-1f388b10524a

import Definitions.hex_f5.hex_30.Def_Prove2MePlanePartitionRoots

open Prove2MePlanePartitionRoots

open scoped BigOperators
theorem solution (x : ℝ) (_hx : 0 < x) : root x 2 < root x 1 ↔ 5 < x := by
  have key : ∀ n, coefficient x n = if n = 0 then 1 else
      x / (n : ℝ) * ∑ k : Fin n, coefficient x (n-1-k.val) *
        (∑ d ∈ (k.val+1).divisors, ((d : ℝ)^2)) := by
    intro n
    unfold coefficient
    rw [Nat.strongRecOn, WellFounded.fix_eq]
    rfl
  have h0 : coefficient x 0 = 1 := by rw [key]; simp
  have h1 : coefficient x 1 = x := by rw [key]; simp [h0]
  have hd : Nat.divisors 2 = {1, 2} := by decide
  have h2 : coefficient x 2 = x * (x + 5) / 2 := by
    rw [key]
    simp [Fin.sum_univ_two, h0, h1, hd]
    ring
  have r1 : root x 1 = x := by simp [root, h1]
  have r2 : root x 2 = Real.sqrt (x * (x + 5) / 2) := by
    rw [root, h2, Real.sqrt_eq_rpow]; norm_num
  rw [r1, r2, Real.sqrt_lt' _hx]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
