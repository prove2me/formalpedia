-- Prove2me | solution 1 for MethodOfTypes.multinomial_prob_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:17:20.941484+00:00
-- url     : https://prove2.me/submissions/416dde26-1b5b-455a-b4b9-273eae28a6c2

import Mathlib

open Finset Nat

namespace MTL

lemma key_nat (k m : ℕ) : k ^ m * k ! ≤ k ^ k * m ! := by
  rcases le_total k m with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.factorial_mul_pow_le_factorial (m := k) (n := j)
    calc k ^ (k + j) * k ! = k ^ k * (k ! * k ^ j) := by ring
      _ ≤ k ^ k * (k ! * (k + 1) ^ j) := by gcongr; omega
      _ ≤ k ^ k * (k + j)! := by gcongr
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (m + j)! ≤ m ! * (m + j) ^ j := by
      have e := Nat.factorial_mul_descFactorial (n := m + j) (k := j) (by omega)
      have h2 := Nat.descFactorial_le_pow (m + j) j
      rw [Nat.add_sub_cancel] at e
      rw [← e]; exact Nat.mul_le_mul_left _ h2
    calc (m + j) ^ m * (m + j)! ≤ (m + j) ^ m * (m ! * (m + j) ^ j) := Nat.mul_le_mul_left _ h1
      _ = (m + j) ^ (m + j) * m ! := by ring

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma mode (c c' : D → ℕ) (h : ∑ d, c' d = ∑ d, c d) :
    Nat.multinomial univ c' * ∏ d, c d ^ c' d ≤ Nat.multinomial univ c * ∏ d, c d ^ c d := by
  have s1 := Nat.multinomial_spec univ c
  have s2 := Nat.multinomial_spec univ c'
  rw [h] at s2
  have hp : 0 < (∏ d, (c d)!) * ∏ d, (c' d)! :=
    Nat.mul_pos (prod_pos fun d _ => Nat.factorial_pos _) (prod_pos fun d _ => Nat.factorial_pos _)
  have key : (∏ d, c d ^ c' d) * ∏ d, (c d)! ≤ (∏ d, c d ^ c d) * ∏ d, (c' d)! := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod' fun d _ => key_nat (c d) (c' d)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc Nat.multinomial univ c' * (∏ d, c d ^ c' d) * ((∏ d, (c d)!) * ∏ d, (c' d)!)
      = ((∏ d, (c' d)!) * Nat.multinomial univ c') * ((∏ d, c d ^ c' d) * ∏ d, (c d)!) := by ring
    _ = (∑ d, c d)! * ((∏ d, c d ^ c' d) * ∏ d, (c d)!) := by rw [s2]
    _ ≤ (∑ d, c d)! * ((∏ d, c d ^ c d) * ∏ d, (c' d)!) := Nat.mul_le_mul_left _ key
    _ = ((∏ d, (c d)!) * Nat.multinomial univ c) * ((∏ d, c d ^ c d) * ∏ d, (c' d)!) := by
        rw [s1]
    _ = Nat.multinomial univ c * (∏ d, c d ^ c d) * ((∏ d, (c d)!) * ∏ d, (c' d)!) := by ring

lemma card_piAntidiag (n : ℕ) : ((univ : Finset D).piAntidiag n).card ≤ (n + 1) ^ Fintype.card D := by
  calc ((univ : Finset D).piAntidiag n).card
      ≤ (Fintype.piFinset fun _ : D => range (n + 1)).card := by
        apply card_le_card
        intro k hk
        rw [mem_piAntidiag] at hk
        rw [Fintype.mem_piFinset]
        intro i
        rw [mem_range]
        have := single_le_sum (f := k) (fun j _ => Nat.zero_le _) (mem_univ i)
        have h2 : ∑ x, k x = n := hk.1
        omega
    _ = (n + 1) ^ Fintype.card D := by simp [Fintype.card_piFinset]

/-- `n^n ≤ (n+1)^{|D|} · multinom(c) · ∏ c_d^{c_d}`. -/
lemma types_nat (c : D → ℕ) :
    (∑ d, c d) ^ (∑ d, c d) ≤
      (∑ d, c d + 1) ^ Fintype.card D * (Nat.multinomial univ c * ∏ d, c d ^ c d) := by
  set n := ∑ d, c d with hn
  have hsum := Finset.sum_pow_eq_sum_piAntidiag (s := (univ : Finset D)) (f := c) n
  calc n ^ n = (∑ d, c d) ^ n := by rw [hn]
    _ = ∑ k ∈ (univ : Finset D).piAntidiag n, Nat.multinomial univ k * ∏ d, c d ^ k d := hsum
    _ ≤ ∑ k ∈ (univ : Finset D).piAntidiag n, Nat.multinomial univ c * ∏ d, c d ^ c d := by
        apply sum_le_sum
        intro k hk
        rw [mem_piAntidiag] at hk
        exact mode c k hk.1
    _ = ((univ : Finset D).piAntidiag n).card * (Nat.multinomial univ c * ∏ d, c d ^ c d) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (n + 1) ^ Fintype.card D * (Nat.multinomial univ c * ∏ d, c d ^ c d) :=
        Nat.mul_le_mul_right _ (card_piAntidiag n)

lemma per_d {n : ℝ} (hn : 0 < n) {f : ℝ} (hf : 0 ≤ f) (k : ℕ) (hk : f = 0 → k = 0) :
    Real.exp ((k : ℝ) - (k : ℝ) ^ 2 / (n * f)) ≤ (n * (f / k)) ^ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have hf' : 0 < f := lt_of_le_of_ne hf (fun h' => by have := hk h'.symm; omega)
    have hkpos : (0:ℝ) < k := by exact_mod_cast h
    have hx0 : 0 < n * (f / k) := by positivity
    rw [← Real.exp_log hx0, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (n * (f / k))⁻¹ = k / (n * f) := by field_simp
    rw [hinv] at h1
    have e : (k:ℝ) - k ^ 2 / (n * f) = k * (1 - k / (n * f)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hkpos.le

end MTL

open MTL in
theorem solution {D : Type*} [Fintype D] [DecidableEq D] (f : D → ℝ)
    (hf0 : ∀ d, 0 ≤ f d) (hf1 : ∑ d, f d = 1) (c : D → ℕ) (hc : ∀ d, f d = 0 → c d = 0) :
    ((((∑ d, c d : ℕ) : ℝ) + 1) ^ Fintype.card D)⁻¹ *
        Real.exp (-(((∑ d, c d : ℕ) : ℝ) *
          ∑ d, ((c d : ℝ) / (∑ d', c d' : ℕ) - f d) ^ 2 / f d)) ≤
      (Nat.multinomial Finset.univ c : ℝ) * ∏ d, f d ^ c d := by
  set n := ∑ d, c d with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hc0 : ∀ d, c d = 0 := fun d => by
      have := single_le_sum (f := c) (fun j _ => Nat.zero_le _) (mem_univ d)
      have h1 : ∑ x, c x = 0 := h0
      omega
    have hm := Nat.multinomial_spec univ c
    simp only [hc0, Nat.factorial_zero, prod_const_one, one_mul, sum_const_zero] at hm
    rw [h0]
    simp [hc0, hm]
  have hnR : (0:ℝ) < n := by exact_mod_cast hpos
  have hT := types_nat c
  rw [← hn] at hT
  have hTR : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ Fintype.card D *
      ((Nat.multinomial univ c : ℝ) * ∏ d, (c d : ℝ) ^ c d) := by
    exact_mod_cast hT
  set Q := ∏ d, (f d / c d) ^ c d with hQ
  have hQ0 : 0 ≤ Q := prod_nonneg fun d _ => pow_nonneg (div_nonneg (hf0 d) (Nat.cast_nonneg _)) _
  have hfac : ∏ d, f d ^ c d = (∏ d, (c d : ℝ) ^ c d) * Q := by
    rw [hQ, ← prod_mul_distrib]
    refine prod_congr rfl fun d _ => ?_
    rcases Nat.eq_zero_or_pos (c d) with h | h
    · rw [h]; simp
    · have : (c d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [← mul_pow, mul_div_cancel₀ _ this]
  have hpow : (n : ℝ) ^ n * Q = ∏ d, ((n : ℝ) * (f d / c d)) ^ c d := by
    rw [hQ, hn, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun d _ => ?_
    rw [mul_pow]
  have hexp : Real.exp (∑ d, ((c d : ℝ) - (c d : ℝ) ^ 2 / (n * f d))) ≤
      ∏ d, ((n : ℝ) * (f d / c d)) ^ c d := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun d _ => (Real.exp_pos _).le)
      fun d _ => per_d hnR (hf0 d) (c d) (hc d)
  have hid : ∑ d, ((c d : ℝ) - (c d : ℝ) ^ 2 / (n * f d)) =
      -((n : ℝ) * ∑ d, ((c d : ℝ) / n - f d) ^ 2 / f d) := by
    have per : ∀ d, (n : ℝ) * (((c d : ℝ) / n - f d) ^ 2 / f d) =
        (c d : ℝ) ^ 2 / (n * f d) - 2 * c d + n * f d := by
      intro d
      rcases (hf0 d).lt_or_eq with h | h
      · field_simp; ring
      · rw [← h, hc d h.symm]; simp
    have hsc : ∑ d, (c d : ℝ) = n := by rw [hn]; push_cast; rfl
    have e1 : ∑ d, ((c d : ℝ) ^ 2 / (n * f d) - 2 * c d + n * f d) =
        ∑ d, (c d : ℝ) ^ 2 / (n * f d) - 2 * n + n := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsc, hf1]; ring
    have e2 : ∑ d, ((c d : ℝ) - (c d : ℝ) ^ 2 / (n * f d)) =
        n - ∑ d, (c d : ℝ) ^ 2 / (n * f d) := by
      rw [sum_sub_distrib, hsc]
    rw [mul_sum]
    simp_rw [per]
    rw [e1, e2]
    ring
  rw [hid] at hexp
  have hD : (0:ℝ) < ((n : ℝ) + 1) ^ Fintype.card D := by positivity
  rw [hfac, inv_mul_le_iff₀ hD]
  calc Real.exp (-((n : ℝ) * ∑ d, ((c d : ℝ) / n - f d) ^ 2 / f d))
      ≤ (n : ℝ) ^ n * Q := by rw [hpow]; exact hexp
    _ ≤ (((n : ℝ) + 1) ^ Fintype.card D *
          ((Nat.multinomial univ c : ℝ) * ∏ d, (c d : ℝ) ^ c d)) * Q :=
        mul_le_mul_of_nonneg_right hTR hQ0
    _ = ((n : ℝ) + 1) ^ Fintype.card D *
          ((Nat.multinomial univ c : ℝ) * ((∏ d, (c d : ℝ) ^ c d) * Q)) := by ring
