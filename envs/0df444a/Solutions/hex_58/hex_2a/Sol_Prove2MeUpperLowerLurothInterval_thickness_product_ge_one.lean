-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.thickness_product_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:29:58.981072+00:00
-- url     : https://prove2.me/submissions/5c68046b-9aeb-4efd-aec9-3242815a9c28

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    1 ≤ ((1 - diameter k) / diameter k) * (diameter k / (1 - diameter k)) ∧
    1 ≤ (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ))) * (((k : ℝ) + diameter k) / (1 - diameter k)) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  have hdiam_pos : 0 < diameter k := by
    unfold diameter
    exact div_pos (by linarith) hdenom_pos
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter
    rw [div_lt_one hdenom_pos]
    nlinarith
  have h1m_pos : 0 < 1 - diameter k := by linarith
  have hdiam_ne : diameter k ≠ 0 := hdiam_pos.ne'
  have h1m_ne : 1 - diameter k ≠ 0 := h1m_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  refine ⟨?_, ?_⟩
  · have h1 : ((1 - diameter k) / diameter k) * (diameter k / (1 - diameter k)) = 1 := by
      field_simp
    linarith
  · have h2 : (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ))) * (((k : ℝ) + diameter k) / (1 - diameter k))
        = (((k : ℝ) - 2) * ((k : ℝ) + diameter k)) / ((k : ℝ) * diameter k) := by
      field_simp
    rw [h2, one_le_div (mul_pos hk_pos hdiam_pos)]
    nlinarith
