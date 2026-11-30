-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_rate_example_random_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:39.447184+00:00
-- url     : https://prove2.me/submissions/8980a663-5d51-42f4-a9ed-c8ff153c2fa7

import Mathlib

open Finset

theorem solution (α : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) (u : ℝ) (hu : 0 < u) (N : ℕ)
    (hN : (u / 2) ^ (-α) ≤ 2 * Real.log N) :
    let β : ℝ := 1 / α - 1 / 2
    let a : ℕ → ℝ := fun k => (2 * Real.log (k + 1)) ^ (-(1 / 2 + β))
    let d : (n : ℕ) → (Fin n → ℕ → ℝ) → ℕ → ℕ → ℝ := fun n ε k m =>
      Real.sqrt ((1 / (n : ℝ)) * ∑ i, (ε i k * a k - ε i m * a m) ^ 2)
    (∀ k : ℕ, N ≤ k → a k ≤ u / 2) ∧
    ∀ (n : ℕ) (ε : Fin n → ℕ → ℝ), (∀ i k, ε i k = 1 ∨ ε i k = -1) →
      (∀ k : ℕ, N ≤ k → d n ε k N ≤ u) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ d n ε k m ≤ u) := by
  intro β a d
  have hβ : 1 / 2 + β = 1 / α := by simp only [β]; ring
  have hpos : 0 < (u / 2) ^ (-α) := Real.rpow_pos_of_pos (by positivity) _
  have hlogN : 0 < 2 * Real.log N := lt_of_lt_of_le hpos hN
  have hN1 : (1 : ℝ) < N := by
    by_contra h
    push Not at h
    have : Real.log N ≤ 0 := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · simp [h0]
      · exact Real.log_nonpos (by positivity) h
    linarith
  have ha0 : ∀ k : ℕ, 0 ≤ a k := fun k => Real.rpow_nonneg (by
    have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    linarith) _
  have hak : ∀ k : ℕ, N ≤ k → a k ≤ u / 2 := by
    intro k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlog : 2 * Real.log N ≤ 2 * Real.log ((k : ℝ) + 1) := by
      have := Real.log_le_log (by linarith) hkN
      linarith
    show (2 * Real.log ((k : ℝ) + 1)) ^ (-(1 / 2 + β)) ≤ u / 2
    rw [hβ]
    calc (2 * Real.log ((k : ℝ) + 1)) ^ (-(1 / α)) ≤ (2 * Real.log N) ^ (-(1 / α)) :=
          Real.rpow_le_rpow_of_nonpos hlogN hlog (by
            have : 0 < 1 / α := by positivity
            linarith)
      _ ≤ ((u / 2) ^ (-α)) ^ (-(1 / α)) :=
          Real.rpow_le_rpow_of_nonpos hpos hN (by
            have : 0 < 1 / α := by positivity
            linarith)
      _ = u / 2 := by
          rw [← Real.rpow_mul (by positivity), show -α * -(1 / α) = 1 by field_simp,
            Real.rpow_one]
  refine ⟨hak, fun n ε hε => ?_⟩
  have hdist : ∀ k m : ℕ, a k ≤ u / 2 → a m ≤ u / 2 → d n ε k m ≤ u := by
    intro k m hk hm
    show Real.sqrt _ ≤ u
    rw [Real.sqrt_le_left hu.le]
    have hterm : ∀ i, (ε i k * a k - ε i m * a m) ^ 2 ≤ u ^ 2 := by
      intro i
      have h1 : |ε i k * a k - ε i m * a m| ≤ u := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have e1 : |ε i k| = 1 := by rcases hε i k with h | h <;> simp [h]
        have e2 : |ε i m| = 1 := by rcases hε i m with h | h <;> simp [h]
        rw [e1, e2, one_mul, one_mul, abs_of_nonneg (ha0 k), abs_of_nonneg (ha0 m)]
        linarith
      have h0 : 0 ≤ |ε i k * a k - ε i m * a m| := abs_nonneg _
      rw [← sq_abs]
      nlinarith
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp; positivity
    · have hn : (0 : ℝ) < n := by exact_mod_cast h0
      calc (1 / (n : ℝ)) * ∑ i, (ε i k * a k - ε i m * a m) ^ 2
          ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, u ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (by positivity)
        _ = u ^ 2 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hNN : N ≤ N := le_rfl
  refine ⟨fun k hk => hdist k N (hak k hk) (hak N hNN), fun k hk => ?_⟩
  by_cases hkN : k ≤ N
  · refine ⟨k, hk, hkN, ?_⟩
    show Real.sqrt _ ≤ u
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      mul_zero, Real.sqrt_zero]
    exact hu.le
  · push Not at hkN
    have hN1' : 1 ≤ N := by exact_mod_cast hN1.le
    exact ⟨N, hN1', le_rfl, hdist k N (hak k hkN.le) (hak N hNN)⟩
