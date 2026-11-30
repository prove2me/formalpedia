-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.weighted_biased_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:37:11.440054+00:00
-- url     : https://prove2.me/submissions/7c75609f-7f42-4045-ba29-42ede37267ce

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem solution (n : ℕ) (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    (σ : Bool) (w : Cube n → ℝ) (hw : ∀ y, |w y| ≤ 1) :
    ∑ B : Cube n → Bool, (∏ y, (1 + β * signValue σ * signValue (B y)) / 2) *
      (if 2 * ε ≤ |(∑ y, w y * signValue (B y)) / (cubeSize n : ℝ) -
          β * signValue σ * ((∑ y, w y) / (cubeSize n : ℝ))| then 1 else 0) ≤
      1 / (4 * (cubeSize n : ℝ) * ε ^ 2) := by
  classical
  set a : ℝ := signValue σ with ha
  have ha2 : a * a = 1 := by rw [ha]; cases σ <;> simp [signValue]
  have haabs : |a| = 1 := by rw [ha]; cases σ <;> simp [signValue]
  set N : ℝ := (cubeSize n : ℝ) with hNdef
  have hN : (Fintype.card (Cube n) : ℝ) = N := by
    simp [N, cubeSize, Fintype.card_fun, ZMod.card]
  have hNpos : 0 < N := by
    rw [hNdef]; unfold cubeSize; positivity
  set w1 : Bool → ℝ := fun b => (1 + β * a * signValue b) / 2 with hw1
  set d : Bool → ℝ := fun b => a * signValue b - β with hd
  have hw1nn : ∀ b, 0 ≤ w1 b := by
    intro b
    have hab : |a * signValue b| ≤ 1 := by
      rw [ha]; cases σ <;> cases b <;> simp [signValue]
    have h1 := (abs_le.mp hab).1
    have h2 := (abs_le.mp hab).2
    simp only [hw1]
    nlinarith
  have s1 : ∑ b, w1 b = 1 := by
    simp [hw1, Fintype.sum_bool, signValue]; ring
  have s2 : ∑ b, w1 b * d b = 0 := by
    simp [hw1, hd, Fintype.sum_bool, signValue]
    linear_combination (β) * ha2
  have s3 : ∑ b, w1 b * d b * d b = 1 - β ^ 2 := by
    simp [hw1, hd, Fintype.sum_bool, signValue]
    linear_combination (1 - 2 * β ^ 2) * ha2
  have key : ∀ y y' : Cube n, ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (d (B y) * d (B y')) =
      if y = y' then 1 - β ^ 2 else 0 := by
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
  have hsec : ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (∑ y, w y * d (B y)) ^ 2 =
      (1 - β ^ 2) * ∑ y, w y ^ 2 := by
    calc ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (∑ y, w y * d (B y)) ^ 2
        = ∑ B : Cube n → Bool, ∑ y, ∑ y',
            w y * w y' * ((∏ z, w1 (B z)) * (d (B y) * d (B y'))) := by
          refine Finset.sum_congr rfl (fun B _ => ?_)
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          ring
      _ = ∑ y, ∑ y', w y * w y' *
            ∑ B : Cube n → Bool, (∏ z, w1 (B z)) * (d (B y) * d (B y')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ y : Cube n, ∑ y' : Cube n, w y * w y' * (if y = y' then 1 - β ^ 2 else 0) := by
          simp only [key]
      _ = (1 - β ^ 2) * ∑ y, w y ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          ring
  have hw2 : ∑ y, w y ^ 2 ≤ N := by
    calc ∑ y, w y ^ 2 ≤ ∑ _y : Cube n, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro y _
          have := hw y
          rw [← sq_abs]; nlinarith [abs_nonneg (w y)]
      _ = N := by simp [hNdef, cubeSize]
  have hsumd : ∀ B : Cube n → Bool, ∑ y, w y * d (B y) =
      a * (∑ y, w y * signValue (B y)) - β * ∑ y, w y := by
    intro B
    simp only [hd, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun y _ => ?_); ring
    · refine Finset.sum_congr rfl (fun y _ => ?_); ring
  have hpt : ∀ B : Cube n → Bool,
      (∏ y, (1 + β * a * signValue (B y)) / 2) *
        (if 2 * ε ≤ |(∑ y, w y * signValue (B y)) / N - β * a * ((∑ y, w y) / N)|
          then (1 : ℝ) else 0) ≤
      (∏ z, w1 (B z)) * (∑ y, w y * d (B y)) ^ 2 / (4 * N ^ 2 * ε ^ 2) := by
    intro B
    have hw : (∏ y, (1 + β * a * signValue (B y)) / 2) = ∏ z, w1 (B z) := rfl
    rw [hw]
    have hP : 0 ≤ ∏ z, w1 (B z) := Finset.prod_nonneg (fun z _ => hw1nn _)
    split_ifs with hc
    · rw [mul_one, le_div_iff₀ (by positivity)]
      rw [hsumd B]
      set S := ∑ y, w y * signValue (B y)
      set W := ∑ y, w y
      have hX : |a * S - β * W| = N * |S / N - β * a * (W / N)| := by
        have : a * S - β * W = a * N * (S / N - β * a * (W / N)) := by
          field_simp
          linear_combination (β * W) * ha2
        rw [this, abs_mul, abs_mul, haabs, abs_of_pos hNpos, one_mul]
      have h1 : 2 * ε * N ≤ |a * S - β * W| := by
        rw [hX]; nlinarith
      have h3 : 0 ≤ 2 * ε * N := by positivity
      have h4 : (2 * ε * N) ^ 2 ≤ (a * S - β * W) ^ 2 := by
        rw [← sq_abs (a * S - β * W)]
        exact pow_le_pow_left₀ h3 h1 2
      have := mul_le_mul_of_nonneg_left h4 hP
      nlinarith
    · rw [mul_zero]; positivity
  have hβ2 : 0 ≤ 1 - β ^ 2 := by nlinarith
  calc _ ≤ ∑ B : Cube n → Bool,
        (∏ z, w1 (B z)) * (∑ y, w y * d (B y)) ^ 2 / (4 * N ^ 2 * ε ^ 2) := by
        apply Finset.sum_le_sum
        intro B _
        have := hpt B
        simpa only [mul_assoc, mul_comm, mul_left_comm] using this
    _ = (1 - β ^ 2) * (∑ y, w y ^ 2) / (4 * N ^ 2 * ε ^ 2) := by rw [← Finset.sum_div, hsec]
    _ ≤ 1 / (4 * N * ε ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (1 - β ^ 2) * (∑ y, w y ^ 2) ≤ N := by
          have h0 : 0 ≤ ∑ y, w y ^ 2 := Finset.sum_nonneg (fun y _ => sq_nonneg _)
          nlinarith
        have h6 : 0 ≤ 4 * N * ε ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h5 h6]
