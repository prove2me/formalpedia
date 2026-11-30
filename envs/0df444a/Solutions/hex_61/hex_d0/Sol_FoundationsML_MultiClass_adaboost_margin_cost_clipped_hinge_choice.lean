-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_margin_cost_clipped_hinge_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:37.996127+00:00
-- url     : https://prove2.me/submissions/4501a7e4-b8cc-4635-bf96-717c20fde8ac

import Mathlib

theorem solution :
    (∀ ϕ₀ : ℝ → ℝ, (∀ u, ϕ₀ u = max 0 (min 1 (1 - u))) →
      Antitone ϕ₀ ∧ LipschitzWith 1 ϕ₀ ∧ (∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ ϕ₀ u) ∧
      (∀ u, ϕ₀ u ≤ Real.exp (-u)) ∧
      ∀ A : ℝ, 0 < A → ∀ z : ℝ, ϕ₀ (z / (min (1 / A) 1 * A)) ≤ ϕ₀ z ∧ ϕ₀ z ≤ Real.exp (-z)) ∧
    ∃ ϕ : ℝ → ℝ, Antitone ϕ ∧ LipschitzWith 1 ϕ ∧ (∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ ϕ u) ∧
      (∀ u, ϕ u ≤ Real.exp (-u)) ∧
      ∃ A z : ℝ, 0 < A ∧ |z| ≤ A ∧ Real.exp (-z) < ϕ (z / (min (1 / A) 1 * A)) := by
  have hexp : ∀ u : ℝ, 1 - u ≤ Real.exp (-u) := fun u => by
    have := Real.add_one_le_exp (-u); linarith
  have hc : ∀ A : ℝ, 0 < A → 0 < min (1 / A) 1 * A ∧ min (1 / A) 1 * A ≤ 1 := by
    intro A hA
    rw [min_mul_of_nonneg _ _ hA.le, one_div, inv_mul_cancel₀ hA.ne', one_mul]
    exact ⟨lt_min one_pos hA, min_le_left _ _⟩
  have hL : LipschitzWith 1 (fun u : ℝ => 1 - u) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, show 1 - a - (1 - b) = -(a - b) by ring,
      abs_neg]
  refine ⟨fun ϕ₀ hϕ => ?_, ?_⟩
  · have hanti : Antitone ϕ₀ := fun a b hab => by
      rw [hϕ, hϕ]; exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
    have hle1 : ∀ u, ϕ₀ u ≤ 1 := fun u => by
      rw [hϕ]; exact max_le zero_le_one (min_le_left _ _)
    have hneg : ∀ u, u ≤ 0 → ϕ₀ u = 1 := fun u hu => by
      rw [hϕ, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hub : ∀ u, ϕ₀ u ≤ Real.exp (-u) := fun u => by
      rw [hϕ]
      exact max_le (Real.exp_pos _).le (le_trans (min_le_right _ _) (hexp u))
    refine ⟨hanti, ?_, ?_, hub, ?_⟩
    · have : ϕ₀ = fun u => max 0 (min 1 (1 - u)) := funext hϕ
      rw [this]
      exact (hL.const_min 1).const_max 0
    · intro u
      split_ifs with hu
      · rw [hneg u hu]
      · rw [hϕ]; exact le_max_left _ _
    · intro A hA z
      obtain ⟨c0, c1⟩ := hc A hA
      refine ⟨?_, hub z⟩
      by_cases hz : 0 ≤ z
      · apply hanti
        rw [le_div_iff₀ c0]; nlinarith
      · rw [hneg z (by linarith)]; exact hle1 _
  · refine ⟨fun u => max 0 (1 - u), fun a b hab => max_le_max le_rfl (by linarith),
      hL.const_max 0, fun u => ?_, fun u => ?_, ?_⟩
    · split_ifs with hu
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact le_max_left _ _
    · exact max_le (Real.exp_pos _).le (hexp u)
    · refine ⟨1 / 100, -(1 / 100), by norm_num, by rw [abs_neg, abs_of_pos (by norm_num)], ?_⟩
      have h1 : min (1 / (1 / 100 : ℝ)) 1 * (1 / 100) = 1 / 100 := by norm_num
      rw [h1, neg_neg]
      have h2 := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h2 ⊢
      linarith
