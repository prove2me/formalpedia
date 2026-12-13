-- Prove2me | solution 1 for KLP2012.Bridges.erlangExpBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:59:09.20947+00:00
-- url     : https://prove2.me/submissions/83944a0b-8ed4-4618-a742-92609e7cb50a

import Mathlib
open scoped BigOperators
noncomputable section

private theorem small_lo (x : ℝ) (hx : 0 ≤ x) :
    (∑ k ∈ Finset.range 12, x ^ k / k.factorial) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx 12
private theorem small_hi (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ (∑ k ∈ Finset.range 12, x ^ k / k.factorial) +
      x ^ 12 * 13 / ((Nat.factorial 12 : ℝ) * 12) :=
  by simpa only [Nat.cast_ofNat, show (12:ℝ)+1=13 by norm_num] using Real.exp_bound' h0 h1 (by decide : 0 < 12)
private theorem eight (x : ℝ) : Real.exp x = Real.exp (x/8)^8 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem solution :
    ((7154/1000000:ℝ) ≤ Real.exp (-(494/100)) ∧ Real.exp (-(49397/10000)) ≤ 7158/1000000)
    ∧ ((1489/1000:ℝ) ≤ Real.exp (3983/10000) ∧ Real.exp (3985/10000) ≤ 149/100)
    ∧ (Real.exp (-(6259/1000)) ≤ 192/100000)
    ∧ ((9844/10000:ℝ) ≤ Real.exp (-(157/10000))) := by
  constructor
  · constructor
    · rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _), eight]
      norm_num
      have h := small_hi (247/400:ℝ) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) h 8
      norm_num at hpow
      exact hpow.trans (by norm_num)
    · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), eight]
      norm_num
      have h := small_lo (49397/80000:ℝ) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      have hpow := pow_le_pow_left₀ (by positivity) h 8
      norm_num at hpow
      exact le_trans (by norm_num) hpow
  constructor
  · constructor
    · have h := small_lo (3983/10000:ℝ) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      exact le_trans (by norm_num) h
    · norm_num
      have h := small_hi (3985/10000:ℝ) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      exact h.trans (by norm_num)
  constructor
  · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), eight]
    norm_num
    have h := small_lo (6259/8000:ℝ) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have hpow := pow_le_pow_left₀ (by positivity) h 8
    norm_num at hpow
    exact le_trans (by norm_num) hpow
  · rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num
    have h := small_hi (157/10000:ℝ) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h.trans (by norm_num)
