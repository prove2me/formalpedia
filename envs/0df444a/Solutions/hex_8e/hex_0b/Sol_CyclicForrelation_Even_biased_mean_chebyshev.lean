-- Prove2me | solution 1 for CyclicForrelation.Even.biased_mean_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:29.712299+00:00
-- url     : https://prove2.me/submissions/1a4887bb-9f7a-40d7-b5d7-53befc5642f9

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

open CyclicForrelation.Even

theorem solution (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε4 : 4 * ε ≤ 1) (σ : Bool) :
    ∑ B : Cube n → Bool, (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
      (if signValue σ * ((∑ y, signValue (B y)) / (cubeSize n : ℝ)) < 2 * ε then 1 else 0) ≤
      1 / (4 * (cubeSize n : ℝ) * ε ^ 2) := by
  classical
  set a : ℝ := signValue σ with ha
  have ha2 : a * a = 1 := by rw [ha]; cases σ <;> simp [signValue]
  set N : ℝ := (cubeSize n : ℝ) with hNdef
  have hN : (Fintype.card (Cube n) : ℝ) = N := by
    simp [N, cubeSize, Fintype.card_fun, ZMod.card]
  have hNpos : 0 < N := by
    rw [hNdef]; unfold cubeSize; positivity
  set w1 : Bool → ℝ := fun b => (1 + 4 * ε * a * signValue b) / 2 with hw1
  set d : Bool → ℝ := fun b => a * signValue b - 4 * ε with hd
  have hw1nn : ∀ b, 0 ≤ w1 b := by
    intro b
    have hab : |a * signValue b| ≤ 1 := by
      rw [ha]; cases σ <;> cases b <;> simp [signValue]
    have := (abs_le.mp hab).1
    simp only [hw1]
    nlinarith
  have s1 : ∑ b, w1 b = 1 := by
    simp [hw1, Fintype.sum_bool, signValue]; ring
  have s2 : ∑ b, w1 b * d b = 0 := by
    simp [hw1, hd, Fintype.sum_bool, signValue]
    linear_combination (4 * ε) * ha2
  have s3 : ∑ b, w1 b * d b * d b = 1 - 16 * ε ^ 2 := by
    simp [hw1, hd, Fintype.sum_bool, signValue]
    linear_combination (1 - 32 * ε ^ 2) * ha2
  have key : ∀ y y' : Cube n, ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (d (B y) * d (B y')) =
      if y = y' then 1 - 16 * ε ^ 2 else 0 := by
    intro y y'
    have hrw : ∀ B : Cube n → Bool, (∏ z, w1 (B z)) * (d (B y) * d (B y')) =
        ∏ z, (w1 (B z) * (if z = y then d (B z) else 1) * (if z = y' then d (B z) else 1)) := by
      intro B
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    simp_rw [hrw]
    rw [← Fintype.prod_sum (fun z b => w1 b * (if z = y then d b else 1) *
      (if z = y' then d b else 1))]
    split_ifs with h
    · subst h
      rw [Finset.prod_eq_single y]
      · simp only [if_true]; exact s3
      · intro z _ hz
        simp only [hz, if_false, mul_one]; exact s1
      · intro h; exact absurd (Finset.mem_univ y) h
    · apply Finset.prod_eq_zero (Finset.mem_univ y)
      simp only [if_true, h, if_false, mul_one]
      exact s2
  have hsec : ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (∑ y, d (B y)) ^ 2 =
      N * (1 - 16 * ε ^ 2) := by
    calc ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (∑ y, d (B y)) ^ 2
        = ∑ B : Cube n → Bool, ∑ y, ∑ y', (∏ z, w1 (B z)) * (d (B y) * d (B y')) := by
          refine Finset.sum_congr rfl (fun B _ => ?_)
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ y, ∑ y', ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (d (B y) * d (B y')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ y : Cube n, ∑ y' : Cube n, (if y = y' then 1 - 16 * ε ^ 2 else 0) := by
          simp only [key]
      _ = N * (1 - 16 * ε ^ 2) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, hN]
  have hsumd : ∀ B : Cube n → Bool, ∑ y, d (B y) = a * (∑ y, signValue (B y)) - 4 * ε * N := by
    intro B
    simp only [hd, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hN]
    ring
  have hpt : ∀ B : Cube n → Bool,
      (∏ y, (1 + 4 * ε * a * signValue (B y)) / 2) *
        (if a * ((∑ y, signValue (B y)) / N) < 2 * ε then (1 : ℝ) else 0) ≤
      (∏ z, w1 (B z)) * (∑ y, d (B y)) ^ 2 / (4 * N ^ 2 * ε ^ 2) := by
    intro B
    have hw : (∏ y, (1 + 4 * ε * a * signValue (B y)) / 2) = ∏ z, w1 (B z) := rfl
    rw [hw]
    have hP : 0 ≤ ∏ z, w1 (B z) := Finset.prod_nonneg (fun z _ => hw1nn _)
    split_ifs with hc
    · rw [mul_one, le_div_iff₀ (by positivity)]
      rw [hsumd B]
      have h1 : a * (∑ y, signValue (B y)) < 2 * ε * N := by
        rw [mul_div_assoc'] at hc
        rwa [div_lt_iff₀ hNpos] at hc
      have h2 : 2 * ε * N < 4 * ε * N - a * (∑ y, signValue (B y)) := by linarith
      have h3 : 0 < 2 * ε * N := by positivity
      have h4 : (2 * ε * N) ^ 2 ≤ (a * (∑ y, signValue (B y)) - 4 * ε * N) ^ 2 := by
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 hP
      nlinarith
    · rw [mul_zero]; positivity
  calc _ ≤ ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (∑ y, d (B y)) ^ 2 / (4 * N ^ 2 * ε ^ 2) :=
        Finset.sum_le_sum (fun B _ => hpt B)
    _ = N * (1 - 16 * ε ^ 2) / (4 * N ^ 2 * ε ^ 2) := by rw [← Finset.sum_div, hsec]
    _ ≤ 1 / (4 * N * ε ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ ε ^ 2 := sq_nonneg ε
        nlinarith [mul_pos hNpos hNpos, sq_nonneg ε, mul_nonneg (mul_nonneg hNpos.le hNpos.le) (sq_nonneg ε)]
