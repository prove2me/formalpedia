-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.boundary_rate_comparison
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T23:11:01.924487+00:00
-- url     : https://prove2.me/submissions/80a44269-5282-402d-aaf1-29af43845345

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_4c.hex_ed.Thm_QAlgorithms_Papers_Independent_Gap48_P07_bernstein_rate_bounds
import Theorems.hex_2f.hex_13.Thm_QAlgorithms_Papers_Independent_Gap48_P07_special_bernstein_modulus

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ContDiff
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Renew46.P11
set_option maxHeartbeats 1000000

private lemma annulusBounds (a b : ℝ) (ha : 0 < a) (g : BernsteinData)
    (hg : SpecialBernstein (bernsteinValue g)) (t : ℝ) (z : ℂ)
    (ht : 0 < t) (hz : 0 ≤ z.re) (hl : a ≤ t * ‖z‖) (hu : t * ‖z‖ ≤ b) :
    (a * Real.exp (-b) / (3 * Real.exp 1)) * bernsteinRate g t ≤ ‖bernsteinValue g z‖ ∧
    ‖bernsteinValue g z‖ ≤ (3 * Real.exp 1 * max 2 b) * bernsteinRate g t := by
  have hx := ha.trans_le hl
  have hr : 0 < ‖z‖ := pos_of_mul_pos_right hx ht.le
  have h := bernstein_rate_bounds g t ht (‖z‖ : ℂ) (by simpa using hr)
  simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h
  have hn : 0 ≤ bernsteinRate g t :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h.2.2)
      (lt_of_lt_of_le zero_lt_two (le_max_left ..))
  obtain ⟨hp, hq⟩ := special_bernstein_modulus g hg z hz
  have hc : 0 < 3 * Real.exp 1 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ (3 * Real.exp 1)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hl (Real.exp_le_exp.mpr (neg_le_neg hu))
        (Real.exp_pos _).le hx.le) hn) (h.1.trans hq)
  · rw [mul_assoc, mul_comm (3 * Real.exp 1)]
    apply (div_le_iff₀ hc).mp
    exact hp.trans (h.2.1.trans (h.2.2.trans
      (mul_le_mul_of_nonneg_right (max_le_max_left 2 hu) hn)))

theorem solution (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta) :
    (∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧ ∀ g : BernsteinData,
      SpecialBernstein (bernsteinValue g) → ∀ (t : ℝ) (z : ℂ),
      0 < t → 0 ≤ z.re → alpha ≤ t * ‖z‖ → t * ‖z‖ ≤ beta →
      c0 * bernsteinRate g t ≤ ‖bernsteinValue g z‖ ∧ ‖bernsteinValue g z‖ ≤ c1 * bernsteinRate g t) ∧
    (alpha = 1 → beta = 1 → ∀ g : BernsteinData,
      SpecialBernstein (bernsteinValue g) → ∀ (t : ℝ) (z : ℂ),
      0 < t → 0 ≤ z.re → t * ‖z‖ = 1 →
      (1 / (3 * (Real.exp 1) ^ 2)) * bernsteinRate g t ≤ ‖bernsteinValue g z‖) := by
  constructor
  · refine ⟨alpha * Real.exp (-beta) / (3 * Real.exp 1), 3 * Real.exp 1 * max 2 beta,
      by positivity, by positivity, annulusBounds alpha beta ha⟩
  · intro _ _ g hg t z ht hz he
    have h := (annulusBounds 1 1 zero_lt_one g hg t z ht hz he.ge he.le).1
    have hc : 1 * Real.exp (-1) / (3 * Real.exp 1) = 1 / (3 * Real.exp 1 ^ 2) := by
      rw [Real.exp_neg]
      field_simp
    rwa [hc] at h

end
