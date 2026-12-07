-- Prove2me | solution 1 for StabExtentRank.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T22:12:05.094784+00:00
-- url     : https://prove2.me/submissions/5a1e6491-ac0c-4ef5-9964-fb92f1d4d2df

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_5_5` (a0688cfb-ff6e-5333-9a32-f4259dfdc819).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 5.5 (Logarithmic inversion; arXiv:2610.06819v1, p. 19). -/
theorem lemma_5_5 :
    ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∀ k L : ℝ, 1 ≤ k → 1 ≤ L →
      L ^ 2 ≤ C * k * Real.logb 2 (1 + k) → c * L ^ 2 / Real.logb 2 (1 + L) ≤ k := by
  intro C hC
  refine ⟨min 1 (1 / (2 * C)), lt_min one_pos (by positivity), ?_⟩
  intro k L hk hL hbound
  have h1L : (2 : ℝ) ≤ 1 + L := by linarith
  have hlogL_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 + L) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (1 + L) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1L
  have hlogL_pos : 0 < Real.logb 2 (1 + L) := by linarith
  rw [div_le_iff₀ hlogL_pos]
  by_cases hkl : L ^ 2 ≤ k
  · have hc1 : min 1 (1 / (2 * C)) ≤ 1 := min_le_left _ _
    have h1 : min 1 (1 / (2 * C)) * L ^ 2 ≤ 1 * L ^ 2 :=
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg L)
    nlinarith
  · push Not at hkl
    have h1k : 1 + k ≤ (1 + L) ^ 2 := by nlinarith
    have hlogk : Real.logb 2 (1 + k) ≤ 2 * Real.logb 2 (1 + L) := by
      calc Real.logb 2 (1 + k)
          ≤ Real.logb 2 ((1 + L) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) h1k
        _ = 2 * Real.logb 2 (1 + L) := by rw [Real.logb_pow]; norm_num
    have hL2 : L ^ 2 ≤ 2 * C * k * Real.logb 2 (1 + L) := by
      have hmul : C * k * Real.logb 2 (1 + k) ≤ C * k * (2 * Real.logb 2 (1 + L)) :=
        mul_le_mul_of_nonneg_left hlogk (by positivity)
      linarith
    have hc2 : min 1 (1 / (2 * C)) ≤ 1 / (2 * C) := min_le_right _ _
    have h1 : min 1 (1 / (2 * C)) * L ^ 2 ≤ (1 / (2 * C)) * L ^ 2 :=
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg L)
    have h2 : (1 / (2 * C)) * L ^ 2 ≤ k * Real.logb 2 (1 + L) := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    linarith

end StabExtentRank

theorem solution :
    ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∀ k L : ℝ, 1 ≤ k → 1 ≤ L →
      L ^ 2 ≤ C * k * Real.logb 2 (1 + k) → c * L ^ 2 / Real.logb 2 (1 + L) ≤ k :=
  StabExtentRank.lemma_5_5
