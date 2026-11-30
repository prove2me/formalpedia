-- Prove2me | solution 1 for FoundationsML.MultiClass.top_down_tree_gini_leaf_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:10.673045+00:00
-- url     : https://prove2.me/submissions/552eb921-36ab-4a36-99a8-51806e3016b3

import Mathlib

open Finset

theorem solution (L t : ℕ) (ht : 0 < t) (hL : L ≤ 2 * t) (w q : Fin L → ℝ)
    (hw : ∀ ℓ, 0 ≤ w ℓ) (hsum : ∑ ℓ, w ℓ ≤ 1) (hq : ∀ ℓ, 0 ≤ q ℓ ∧ q ℓ ≤ 1) (γ : ℝ) :
    let ε : ℝ := ∑ ℓ, w ℓ * min (q ℓ) (1 - q ℓ)
    let G : ℝ := ∑ ℓ, w ℓ * (4 * q ℓ * (1 - q ℓ))
    G ≤ 4 * ε ∧
    (0 < ε → ∃ ℓ, ε / (2 * t) ≤ w ℓ ∧ ε / 2 ≤ min (q ℓ) (1 - q ℓ) ∧
      4 * γ ^ 2 * w ℓ * min (q ℓ) (1 - q ℓ) ^ 2 ≤ w ℓ * (16 * γ ^ 2 * (q ℓ * (1 - q ℓ)) ^ 2) ∧
      γ ^ 2 * ε ^ 3 / (2 * t) ≤ 4 * γ ^ 2 * w ℓ * min (q ℓ) (1 - q ℓ) ^ 2 ∧
      γ ^ 2 * G ^ 3 / (128 * t) ≤ γ ^ 2 * ε ^ 3 / (2 * t)) := by
  intro ε G
  have hmin : ∀ ℓ, q ℓ * (1 - q ℓ) ≤ min (q ℓ) (1 - q ℓ) ∧
      min (q ℓ) (1 - q ℓ) ≤ 2 * (q ℓ * (1 - q ℓ)) ∧ 0 ≤ min (q ℓ) (1 - q ℓ) ∧
      min (q ℓ) (1 - q ℓ) ≤ 1 / 2 := by
    intro ℓ
    obtain ⟨h0, h1⟩ := hq ℓ
    rcases le_total (q ℓ) (1 - q ℓ) with h | h
    · rw [min_eq_left h]; refine ⟨by nlinarith, by nlinarith, h0, by linarith⟩
    · rw [min_eq_right h]; refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩
  have hG : G ≤ 4 * ε := by
    simp only [G, ε, mul_sum]
    refine sum_le_sum fun ℓ _ => ?_
    have := mul_le_mul_of_nonneg_left (hmin ℓ).1 (hw ℓ)
    nlinarith
  have hG0 : 0 ≤ G := sum_nonneg fun ℓ _ => mul_nonneg (hw ℓ) (by
    obtain ⟨h0, h1⟩ := hq ℓ; nlinarith)
  refine ⟨hG, fun hε => ?_⟩
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hLR : (L : ℝ) ≤ 2 * t := by exact_mod_cast hL
  -- existence of a good leaf
  obtain ⟨ℓ, h1, h2⟩ : ∃ ℓ, ε / (2 * t) ≤ w ℓ ∧ ε / 2 ≤ min (q ℓ) (1 - q ℓ) := by
    by_contra hcon
    push Not at hcon
    have hterm : ∀ ℓ, w ℓ * min (q ℓ) (1 - q ℓ) < ε / (4 * t) + w ℓ * (ε / 2) := by
      intro ℓ
      obtain ⟨_, _, m0, m1⟩ := hmin ℓ
      by_cases hl : ε / (2 * t) ≤ w ℓ
      · have := hcon ℓ hl
        have : w ℓ * min (q ℓ) (1 - q ℓ) ≤ w ℓ * (ε / 2) :=
          mul_le_mul_of_nonneg_left this.le (hw ℓ)
        have : 0 < ε / (4 * t) := by positivity
        linarith
      · push Not at hl
        have : w ℓ * min (q ℓ) (1 - q ℓ) ≤ w ℓ * (1 / 2) := mul_le_mul_of_nonneg_left m1 (hw ℓ)
        have : ε / (4 * t) = ε / (2 * t) / 2 := by field_simp; ring
        nlinarith [mul_nonneg (hw ℓ) hε.le]
    have hL0 : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · subst h; simp [ε] at hε
      · exact h
    have hlt : ε < ∑ ℓ : Fin L, (ε / (4 * t) + w ℓ * (ε / 2)) :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.2 ⟨⟨0, hL0⟩⟩) fun ℓ _ => hterm ℓ
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at hlt
    have : (L : ℝ) * (ε / (4 * t)) ≤ ε / 2 := by
      rw [show (L : ℝ) * (ε / (4 * t)) = (L / (2 * t)) * (ε / 2) by field_simp; ring]
      have : (L : ℝ) / (2 * t) ≤ 1 := by rw [div_le_one (by positivity)]; exact hLR
      nlinarith
    nlinarith
  obtain ⟨m1, m2, m0, _⟩ := hmin ℓ
  refine ⟨ℓ, h1, h2, ?_, ?_, ?_⟩
  · have : min (q ℓ) (1 - q ℓ) ^ 2 ≤ 4 * (q ℓ * (1 - q ℓ)) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg γ) (hw ℓ))
    nlinarith
  · have hε2 : (ε / 2) ^ 2 ≤ min (q ℓ) (1 - q ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have : ε / (2 * t) * (ε / 2) ^ 2 ≤ w ℓ * min (q ℓ) (1 - q ℓ) ^ 2 :=
      mul_le_mul h1 hε2 (by positivity) (hw ℓ)
    have e : γ ^ 2 * ε ^ 3 / (2 * t) = 4 * γ ^ 2 * (ε / (2 * t) * (ε / 2) ^ 2) := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * γ ^ 2)
    linarith
  · have h3 : G ^ 3 ≤ (4 * ε) ^ 3 := pow_le_pow_left₀ hG0 hG 3
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg γ)
    nlinarith [sq_nonneg γ, htR]
