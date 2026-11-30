-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_least_nondecrease_index_minimizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:39:16.805028+00:00
-- url     : https://prove2.me/submissions/f14b2ab1-8c16-4911-8d2f-b481aafd9e5b

import Mathlib

theorem solution :
    (∀ g : ℕ → ℝ, (∀ k, 1 ≤ k → g k ≤ g (k + 1) → ∀ j, k ≤ j → g k ≤ g j) →
      ∀ kstar, 1 ≤ kstar → g kstar ≤ g (kstar + 1) →
        (∀ j, 1 ≤ j → j < kstar → ¬ g j ≤ g (j + 1)) →
        ∀ j, 1 ≤ j → g kstar ≤ g j) ∧
    (∃ g : ℕ → ℝ, (∀ k, 1 ≤ k → g k ≤ g (k + 1) → ∀ j, k ≤ j → g k ≤ g j) ∧
      ¬ g 1 ≤ g 2 ∧ ¬ g 2 ≤ g 3 ∧ g 3 ≤ g 4 ∧ ¬ g 4 ≤ g 5 ∧
      (∀ k, 5 ≤ k → g k ≤ g (k + 1)) ∧ g 3 < g 5) := by
  refine ⟨?_, ?_⟩
  · intro g hass kstar hk hP hmin j hj
    rcases le_or_gt kstar j with hkj | hjk
    · exact hass kstar hk hP j hkj
    · have key : ∀ d j, 1 ≤ j → j + d = kstar → g kstar ≤ g j := by
        intro d
        induction d with
        | zero => intro j _ hjd; simp at hjd; rw [hjd]
        | succ d ih =>
          intro j hj1 hjd
          have h1 := ih (j + 1) (by omega) (by omega)
          have h2 := hmin j hj1 (by omega)
          push Not at h2
          linarith
      exact key (kstar - j) j hj (by omega)
  · let g : ℕ → ℝ := fun k =>
      if k = 1 then 10 else if k = 2 then 9 else if k = 3 then 1 else if k = 4 then 5 else 4
    have hge : ∀ k, 1 ≤ g k := by
      intro k; simp only [g]; split_ifs <;> norm_num
    have htail : ∀ k, 5 ≤ k → g k = 4 := by
      intro k hk
      simp only [g, if_neg (show k ≠ 1 by omega), if_neg (show k ≠ 2 by omega),
        if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega)]
    refine ⟨g, ?_, by norm_num [g], by norm_num [g], by norm_num [g], by norm_num [g], ?_, ?_⟩
    · intro k hk hP j hkj
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with h | h | h | h | h
      · subst h; norm_num [g] at hP
      · subst h; norm_num [g] at hP
      · subst h
        have : g 3 = 1 := by norm_num [g]
        rw [this]; exact hge j
      · subst h; norm_num [g] at hP
      · rw [htail k h, htail j (by omega)]
    · intro k hk
      rw [htail k hk, htail (k + 1) (by omega)]
    · rw [htail 5 le_rfl]; norm_num [g]
