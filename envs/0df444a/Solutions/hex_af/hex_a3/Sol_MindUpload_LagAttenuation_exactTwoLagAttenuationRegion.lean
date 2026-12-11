-- Prove2me | solution 1 for MindUpload.LagAttenuation.exactTwoLagAttenuationRegion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:53:07.44975+00:00
-- url     : https://prove2.me/submissions/19231935-e8da-449b-b99e-be9c5722bbfb

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem solution (c d : ℝ) :
    (∃ h l : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ |l| ≤ 1 ∧
      c = h*l ∧ d = h*l^2) ↔ c^2 ≤ d ∧ d ≤ |c| := by
  constructor
  · rintro ⟨h, l, h0, h1, hl, rfl, rfl⟩
    have hl2 : l^2 ≤ 1 := by
      have := sq_abs l
      nlinarith [abs_nonneg l]
    have habs : |h*l| = h*|l| := by rw [abs_mul, abs_of_nonneg h0]
    constructor
    · nlinarith [sq_nonneg l, mul_nonneg h0 (sq_nonneg l), mul_nonneg (sub_nonneg.2 h1) (mul_nonneg h0 (sq_nonneg l))]
    · rw [habs]
      have : l^2 = |l| * |l| := by rw [← sq_abs]; ring
      have h3 : |l| * |l| ≤ |l| := by nlinarith [abs_nonneg l]
      calc h*l^2 = h*(|l| * |l|) := by rw [this]
        _ ≤ h*|l| := mul_le_mul_of_nonneg_left h3 h0
  · rintro ⟨h1, h2⟩
    by_cases hc : c = 0
    · subst hc
      have : d = 0 := by simp at h1 h2; linarith
      subst this
      exact ⟨0, 0, le_refl _, by norm_num, by simp, by simp, by simp⟩
    · have cp : 0 < c^2 := by positivity
      have dp : 0 < d := lt_of_lt_of_le cp h1
      have ac : 0 < |c| := abs_pos.2 hc
      refine ⟨c^2/d, d/c, by positivity, ?_, ?_, ?_, ?_⟩
      · rw [div_le_one dp]; exact h1
      · rw [abs_div, abs_of_pos dp, div_le_one ac]; exact h2
      · field_simp
      · field_simp
