-- Prove2me | solution 1 for SpecBeyondKW.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:20:08.8291+00:00
-- url     : https://prove2.me/submissions/8c48c088-5f0a-426b-8aa1-304e0188df80

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

lemma shift_sum (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range (m + 2), ((m+1).choose x : ℝ) * p ^ x * (1 - p) ^ (m + 1 - x) * (x : ℝ) * f x
      = ((m:ℝ)+1) * p * ∑ y ∈ Finset.range (m + 1), (m.choose y : ℝ) * p ^ y * (1 - p) ^ (m - y) * f (y+1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h := Nat.add_one_mul_choose_eq m y
  have h' : ((m:ℝ)+1) * (m.choose y : ℝ) = ((m+1).choose (y+1) : ℝ) * ((y:ℝ)+1) := by exact_mod_cast h
  have e : m + 1 - (y+1) = m - y := by omega
  rw [e]; push_cast
  calc _ = (((m+1).choose (y+1) : ℝ) * ((y:ℝ)+1)) * p^y * p * (1-p)^(m-y) * f (y+1) := by ring
    _ = _ := by rw [← h']; ring

lemma wsum_one (m : ℕ) (p : ℝ) :
    ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) = 1 := by
  have := (add_pow p (1-p) m).symm
  have e : p + (1 - p) = 1 := by ring
  rw [e, one_pow] at this
  refine Eq.trans ?_ this; refine Finset.sum_congr rfl fun x _ => ?_; ring

lemma key (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ k m : ℕ, ∀ c : ℝ, 0 ≤ c →
    ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) * ((x : ℝ) + c) ^ k
      ≤ ((k:ℝ) + c + m * p) ^ k := by
  have hq : 0 ≤ 1 - p := by linarith
  have wnn : ∀ m x : ℕ, 0 ≤ (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) := fun m x => by positivity
  intro k
  induction k with
  | zero => intro m c hc; simp [wsum_one]
  | succ k ih =>
    intro m c hc
    have hmp : 0 ≤ (m:ℝ) * p := by positivity
    -- split (x+c)^(k+1) = x*(x+c)^k + c*(x+c)^k
    have split : ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) * ((x : ℝ) + c) ^ (k+1)
        = ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) * (x:ℝ) * ((x : ℝ) + c) ^ k
          + c * ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) * ((x : ℝ) + c) ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_; ring
    have B := ih m c hc
    have hcB : c * ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) * ((x : ℝ) + c) ^ k
        ≤ c * ((k:ℝ) + 1 + c + m * p) ^ k := by
      apply mul_le_mul_of_nonneg_left _ hc
      refine B.trans ?_
      apply pow_le_pow_left₀ (by positivity); linarith
    have hfirst : ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) * (x:ℝ) * ((x : ℝ) + c) ^ k
        ≤ (m * p) * ((k:ℝ) + 1 + c + m * p) ^ k := by
      cases m with
      | zero => simp
      | succ m =>
        have := shift_sum m p (fun x => ((x:ℝ) + c) ^ k)
        rw [this]
        have I := ih m (c+1) (by linarith)
        have I2 : ∑ y ∈ Finset.range (m + 1), (m.choose y : ℝ) * p ^ y * (1 - p) ^ (m - y) * (((y+1 : ℕ):ℝ) + c) ^ k
            ≤ ((k:ℝ) + 1 + c + (m+1:ℕ) * p) ^ k := by
          refine le_trans (le_of_eq ?_) (I.trans ?_)
          · refine Finset.sum_congr rfl fun y _ => ?_
            push_cast; ring_nf
          · apply pow_le_pow_left₀ (by positivity)
            push_cast; nlinarith
        push_cast at I2 ⊢
        have h1 : 0 ≤ ((m:ℝ)+1) * p := by positivity
        nlinarith [mul_le_mul_of_nonneg_left I2 h1]
    rw [split]
    push_cast
    calc _ ≤ (((m:ℝ)) * p) * ((k:ℝ) + 1 + c + m * p) ^ k + c * ((k:ℝ) + 1 + c + m * p) ^ k := add_le_add hfirst hcB
      _ = ((m:ℝ)*p + c) * ((k:ℝ) + 1 + c + m * p) ^ k := by ring
      _ ≤ ((k:ℝ) + 1 + c + m * p) * ((k:ℝ) + 1 + c + m * p) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = _ := by rw [← pow_succ']


theorem solution (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x : ℝ) ^ k ≤
      2 ^ k * ((k : ℝ) ^ k + (n : ℝ) ^ k * p ^ k) := by
  have h := key p hp0 hp1 k n 0 le_rfl
  simp only [add_zero] at h
  refine h.trans ?_
  have hn : 0 ≤ (n:ℝ) * p := by positivity
  have hk : (0:ℝ) ≤ k := by positivity
  calc ((k:ℝ) + n * p) ^ k ≤ (2 * max (k:ℝ) (n*p)) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        have := le_max_left (k:ℝ) (n*p); have := le_max_right (k:ℝ) (n*p); linarith
    _ = 2^k * (max (k:ℝ) (n*p)) ^ k := by rw [mul_pow]
    _ ≤ 2^k * ((k:ℝ)^k + (n*p)^k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total (k:ℝ) (n*p) with h | h
        · rw [max_eq_right h]; have : (0:ℝ) ≤ (k:ℝ)^k := by positivity
          linarith
        · rw [max_eq_left h]; have : (0:ℝ) ≤ (n*p)^k := by positivity
          linarith
    _ = _ := by rw [mul_pow]
