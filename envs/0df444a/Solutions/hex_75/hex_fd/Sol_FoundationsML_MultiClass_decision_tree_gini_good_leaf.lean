-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_gini_good_leaf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:57:13.565003+00:00
-- url     : https://prove2.me/submissions/b0df1146-a90a-434a-9702-cf94aa10d33e

import Mathlib

theorem solution (t n : ℕ) (ht : 1 ≤ t) (hn : n ≤ t) (w q : Fin n → ℝ)
    (hw0 : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1) (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (γ : ℝ) :
    let ε : ℝ := ∑ l, w l * min (q l) (1 - q l)
    let G : ℝ := ∑ l, w l * (4 * q l * (1 - q l))
    G ≤ 4 * ε ∧ ε ≤ G / 2 ∧
    ∃ l, ε / (2 * t) ≤ w l ∧ ε / 2 ≤ min (q l) (1 - q l) ∧
      γ ^ 2 * G ^ 3 / (128 * t) ≤ w l * (16 * γ ^ 2 * (q l * (1 - q l)) ^ 2) := by
  intro ε G
  have htpos : (0:ℝ) < t := by exact_mod_cast ht
  have hnt : (n:ℝ) ≤ t := by exact_mod_cast hn
  -- pointwise: min ≤ q(1-q)·2 and 4q(1-q) ≤ 4 min ... precisely m/2 ≤ q(1-q) ≤ m
  have hpt : ∀ l, min (q l) (1 - q l) / 2 ≤ q l * (1 - q l) ∧
      q l * (1 - q l) ≤ min (q l) (1 - q l) := by
    intro l
    have h0 := hq0 l; have h1 := hq1 l
    rcases le_total (q l) (1 - q l) with h | h
    · rw [min_eq_left h]; constructor <;> nlinarith
    · rw [min_eq_right h]; constructor <;> nlinarith
  have hGe : G ≤ 4 * ε := by
    simp only [G, ε, Finset.mul_sum]
    apply Finset.sum_le_sum; intro l _
    have := (hpt l).2; have := hw0 l
    nlinarith
  have hεG : ε ≤ G / 2 := by
    simp only [G, ε]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro l _
    have := (hpt l).1; have := hw0 l
    nlinarith
  refine ⟨hGe, hεG, ?_⟩
  have hε0 : 0 ≤ ε := Finset.sum_nonneg (fun l _ => mul_nonneg (hw0 l)
    (le_min (hq0 l) (by linarith [hq1 l])))
  -- existence of a good leaf
  have hgood : ∃ l, ε / (2 * t) ≤ w l ∧ ε / 2 ≤ min (q l) (1 - q l) := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ l, w l * min (q l) (1 - q l) ≤ ε / (4 * t) + w l * (ε / 2) := by
      intro l
      have hm0 : 0 ≤ min (q l) (1 - q l) := le_min (hq0 l) (by linarith [hq1 l])
      have hm1 : min (q l) (1 - q l) ≤ 1 / 2 := by
        rcases le_total (q l) (1 - q l) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      by_cases hwl : ε / (2 * t) ≤ w l
      · have := hcon l hwl
        have h2 : w l * min (q l) (1 - q l) ≤ w l * (ε / 2) :=
          mul_le_mul_of_nonneg_left this.le (hw0 l)
        have : 0 ≤ ε / (4 * t) := by positivity
        linarith
      · push Not at hwl
        have h2 : w l * min (q l) (1 - q l) ≤ w l * (1 / 2) :=
          mul_le_mul_of_nonneg_left hm1 (hw0 l)
        have h3 : w l * (1 / 2) ≤ ε / (4 * t) := by
          have : ε / (4 * t) = ε / (2 * t) * (1 / 2) := by field_simp; ring
          rw [this]; nlinarith
        have : 0 ≤ w l * (ε / 2) := mul_nonneg (hw0 l) (by linarith)
        linarith
    have hsum : ε ≤ n * (ε / (4 * t)) + ε / 2 := by
      calc ε = ∑ l, w l * min (q l) (1 - q l) := rfl
        _ ≤ ∑ l, (ε / (4 * t) + w l * (ε / 2)) := Finset.sum_le_sum (fun l _ => hle l)
        _ = n * (ε / (4 * t)) + ε / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1]; simp
    have h4 : (n:ℝ) * (ε / (4 * t)) ≤ ε / 4 := by
      have : (n:ℝ) * (ε / (4 * t)) = (n / t) * (ε / 4) := by field_simp
      rw [this]
      have : (n:ℝ) / t ≤ 1 := by rw [div_le_one htpos]; exact hnt
      nlinarith
    have hεpos : 0 < ε := by
      by_contra hneg; push Not at hneg
      have hε : ε = 0 := le_antisymm hneg hε0
      -- then any leaf works: n ≥ 1 since Σ w = 1
      have hn1 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at hw1
        · exact h
      have := hcon ⟨0, hn1⟩ (by rw [hε]; simp [hw0])
      rw [hε, zero_div] at this
      have h5 : 0 ≤ min (q ⟨0, hn1⟩) (1 - q ⟨0, hn1⟩) := le_min (hq0 _) (by linarith [hq1 ⟨0, hn1⟩])
      linarith
    linarith
  obtain ⟨l, hwl, hml⟩ := hgood
  refine ⟨l, hwl, hml, ?_⟩
  have hql := (hpt l).1
  -- (q(1-q))^2 ≥ ε²/16
  have hqq : ε / 4 ≤ q l * (1 - q l) := by linarith
  have hqq2 : (ε / 4) ^ 2 ≤ (q l * (1 - q l)) ^ 2 := pow_le_pow_left₀ (by positivity) hqq 2
  have hG3 : G ^ 3 ≤ (4 * ε) ^ 3 := by
    have hG0 : 0 ≤ G := Finset.sum_nonneg (fun l _ => mul_nonneg (hw0 l)
      (by have := hq0 l; have := hq1 l; nlinarith))
    exact pow_le_pow_left₀ hG0 hGe 3
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  calc γ ^ 2 * G ^ 3 / (128 * t) ≤ γ ^ 2 * (4 * ε) ^ 3 / (128 * t) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hG3 hγ2
    _ = ε / (2 * t) * (16 * γ ^ 2 * (ε / 4) ^ 2) := by field_simp; ring
    _ ≤ w l * (16 * γ ^ 2 * (q l * (1 - q l)) ^ 2) := by
        apply mul_le_mul hwl _ (by positivity) (hw0 l)
        exact mul_le_mul_of_nonneg_left hqq2 (by positivity)
