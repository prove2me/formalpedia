-- Prove2me | solution 1 for HuKim2026AlternatingSum.three_adic_quarter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:14:10.658191+00:00
-- url     : https://prove2.me/submissions/a4a748c6-9748-45b8-8a85-b28e0fe80b3d

import Mathlib
open Finset Filter Topology

theorem solution :
    Tendsto (fun n : ℕ => ∑ k ∈ range n,
      (((if k = 0 then 1 else if Odd k then 2 else 0 : ℕ) : ℚ_[3]) * 3 ^ k)) atTop (𝓝 (1 / 4)) := by
  have key : ∀ n : ℕ, ∑ k ∈ range (n+1),
      (((if k = 0 then 1 else if Odd k then 2 else 0 : ℕ) : ℚ_[3]) * 3 ^ k)
      = 1/4 + 3/4 * (9 : ℚ_[3]) ^ ((n+1)/2) := by
    intro n
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have h1 : (2*m+1+1)/2 = m+1 := by omega
        have h2 : (2*m+1)/2 = m := by omega
        have ho : Odd (2*m+1) := ⟨m, by ring⟩
        have hne : (2*m+1) ≠ 0 := by omega
        rw [h1, h2]
        simp only [hne, ho, if_true, if_false]
        have e : (3:ℚ_[3])^(2*m+1) = 3 * 9^m := by
          rw [pow_succ, pow_mul]; norm_num; ring
        rw [e, pow_succ]; push_cast; ring
      · have h1 : (2*m+1+1)/2 = m+1 := by omega
        have h2 : (2*m+1+1+1)/2 = m+1 := by omega
        have ho : ¬ Odd (2*m+1+1) := by
          rw [Nat.not_odd_iff_even]; exact ⟨m+1, by ring⟩
        have hne : (2*m+1+1) ≠ 0 := by omega
        rw [h1, h2]
        simp [hne, ho]
  have h9 : Tendsto (fun n : ℕ => (9 : ℚ_[3]) ^ ((n+1)/2)) atTop (𝓝 0) := by
    have hn : ‖(9 : ℚ_[3])‖ < 1 := by
      have e9 : (9 : ℚ_[3]) = ((3:ℕ):ℚ_[3]) ^ 2 := by norm_num
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [e9, Padic.norm_p_pow]
      norm_num
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)
    refine this.comp ?_
    refine tendsto_atTop_atTop.2 fun b => ⟨2*b, fun a ha => by omega⟩
  have h2 : Tendsto (fun n : ℕ => (1/4 : ℚ_[3]) + 3/4 * (9 : ℚ_[3]) ^ ((n+1)/2)) atTop (𝓝 (1/4 + 3/4 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h9)
  rw [mul_zero, add_zero] at h2
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h2.congr (fun n => (key n).symm)
