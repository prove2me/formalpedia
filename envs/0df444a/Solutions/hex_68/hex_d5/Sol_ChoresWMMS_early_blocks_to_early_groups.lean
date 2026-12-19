-- Prove2me | solution 1 for ChoresWMMS.early_blocks_to_early_groups
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:43:47.705819+00:00
-- url     : https://prove2.me/submissions/7553e4db-1d26-4b2c-b74a-49e318f49f46

import Theorems.hex_69.hex_8c.Thm_ChoresWMMS_observation_1_direct

open ChoresWMMS Finset

theorem solution (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (A : T4Item k → T4Agent k) (β : ℝ) (hβ : β < 2)
    (hA : IsApproxWMMS (thm4Instance k) β A) :
    (∀ (i : ℕ), 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.itemGroup x ≤ i →
      T4.agentGroup (A x) ≤ i) ∧
    (∀ x : T4Item k, T4.isM2 2 x = true → T4.agentGroup (A x) ≤ 2) := by
  have hgen : ∀ (i : ℕ), 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.itemGroup x ≤ i →
      T4.agentGroup (A x) ≤ i := by
    intro i hi1 hik x hx
    apply observation_1_direct ϵ hϵ0 hϵ1 k hk A β hβ hA i hi1 hik x
    rcases x with u | ⟨g, p | p⟩
    · simp [T4.inB]; omega
    · simp only [T4.itemGroup] at hx
      simp [T4.inB]; omega
    · simp only [T4.itemGroup] at hx
      simp [T4.inB]; omega
  refine ⟨hgen, ?_⟩
  intro x hx
  have he2 : (ϵ : ℝ) ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ϵ ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hk5 : 4 < k := by exact_mod_cast lt_trans h4 hk
  apply hgen 2 (by norm_num) (by omega) x
  rcases x with u | ⟨g, p | p⟩
  · simp [T4.isM2] at hx
  · simp [T4.isM2] at hx
  · simp only [T4.isM2, decide_eq_true_eq] at hx
    simp only [T4.itemGroup]; omega
