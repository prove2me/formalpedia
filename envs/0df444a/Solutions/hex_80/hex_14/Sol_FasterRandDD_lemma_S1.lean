-- Prove2me | solution 1 for FasterRandDD.lemma_S1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T16:15:56.592698+00:00
-- url     : https://prove2.me/submissions/6afe2fb0-392e-4d58-ae9c-8f9e74a8c5f9

import Mathlib
open Polynomial

lemma split_sum (m : ℕ) (g : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (m * M), g n = ∑ q ∈ Finset.range M, ∑ d ∈ Finset.range m, g (d + m * q) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    congr 1; ring

lemma w_split (m : ℕ) (hm : 2 ≤ m) (y : ℕ → ℝ) (hy0 : y 0 = 1) (d q : ℕ) (hd : d < m) :
    ((Nat.digits m (d + m * q)).map y).prod = y d * ((Nat.digits m q).map y).prod := by
  by_cases h : d ≠ 0 ∨ q ≠ 0
  · rw [Nat.digits_add m (by omega) d q hd h]; simp
  · push_neg at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hy0]

lemma mono (m : ℕ) (hm : 2 ≤ m) (y : ℕ → ℝ) (hsum : ∑ i ∈ Finset.range m, y i = 0) (hy0 : y 0 = 1) :
    ∀ k j : ℕ, j < k → ∑ n ∈ Finset.range (m ^ k), ((Nat.digits m n).map y).prod * (n : ℝ) ^ j = 0 := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [pow_succ', split_sum]
    have : ∀ q ∈ Finset.range (m ^ k), ∑ d ∈ Finset.range m,
        ((Nat.digits m (d + m * q)).map y).prod * ((↑(d + m * q) : ℝ)) ^ j =
        ((Nat.digits m q).map y).prod * ∑ i ∈ Finset.range j, (j.choose i : ℝ) * (m : ℝ) ^ i * (q : ℝ) ^ i *
          ∑ d ∈ Finset.range m, y d * (d : ℝ) ^ (j - i) := by
      intro q _
      have h1 : ∀ d ∈ Finset.range m, ((Nat.digits m (d + m * q)).map y).prod * ((↑(d + m * q) : ℝ)) ^ j
          = ((Nat.digits m q).map y).prod * (y d * ((d : ℝ) + m * q) ^ j) := by
        intro d hd
        rw [w_split m hm y hy0 d q (Finset.mem_range.mp hd)]; push_cast; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      have h2 : ∀ d ∈ Finset.range m, y d * ((d : ℝ) + m * q) ^ j =
          ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (m : ℝ) ^ i * (q : ℝ) ^ i * (y d * (d : ℝ) ^ (j - i)) := by
        intro d _
        rw [add_comm, add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_comm, Finset.sum_range_succ]
      simp_rw [← Finset.mul_sum]
      simp [hsum]
    rw [Finset.sum_congr rfl this]
    have e : ∀ q ∈ Finset.range (m ^ k), ((Nat.digits m q).map y).prod * ∑ i ∈ Finset.range j, (j.choose i : ℝ) * (m : ℝ) ^ i * (q : ℝ) ^ i *
          ∑ d ∈ Finset.range m, y d * (d : ℝ) ^ (j - i) = ∑ i ∈ Finset.range j, ((j.choose i : ℝ) * (m : ℝ) ^ i * ∑ d ∈ Finset.range m, y d * (d : ℝ) ^ (j - i)) * (((Nat.digits m q).map y).prod * (q : ℝ) ^ i) := by
      intro q _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum, ih i (by have := Finset.mem_range.mp hi; omega), mul_zero]

theorem solution (m : ℕ) (hm : 2 ≤ m) (y : ℕ → ℝ)
    (hsum : ∑ i ∈ Finset.range m, y i = 0) (hy0 : y 0 = 1)
    (p : Polynomial ℝ) (k₁ k₂ : ℕ) (hp : p.natDegree ≤ k₁) (hk : k₁ < k₂) :
    ∑ n ∈ Finset.range (m ^ k₂), ((Nat.digits m n).map y).prod * p.eval (n : ℝ) = 0 := by
  have : ∀ n : ℕ, p.eval (n : ℝ) = ∑ j ∈ Finset.range (k₁ + 1), p.coeff j * (n : ℝ) ^ j := by
    intro n
    rw [eval_eq_sum_range' (by omega : p.natDegree < k₁ + 1)]
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have h := mono m hm y hsum hy0 k₂ j (by have := Finset.mem_range.mp hj; omega)
  calc _ = ∑ n ∈ Finset.range (m ^ k₂), p.coeff j * (((Nat.digits m n).map y).prod * (n : ℝ) ^ j) := by
        apply Finset.sum_congr rfl; intros; ring
    _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]