-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:19.400443+00:00
-- url     : https://prove2.me/submissions/ccfb8000-d37a-4ce0-ae96-9aaba207b96b

import Mathlib
import Definitions.hex_60.hex_cc.Def_ExplicitTensorBarrier694_Explicit_Explicitness
import Theorems.hex_53.hex_1e.Thm_ExplicitTensorBarrier694_Explicit_Supplement_theorem_3_5
import Theorems.hex_dc.hex_b8.Thm_ExplicitTensorBarrier694_Explicit_explicitFamily_polynomialTimeExplicit

open ExplicitTensorBarrier694.Explicit

namespace MainAux

/-- For `0 < n < 16`, the bound `3n - 11 n^{3/4}` is nonpositive. -/
lemma small_bound (n : ℕ) (hn0 : 0 < n) (hn : n < 16) :
    3 * (n : ℝ) - 11 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ 0 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hpos]; norm_num
  have h14 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h16 : (n : ℝ) ≤ 16 := by exact_mod_cast hn.le
    calc (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hpos.le h16 (by norm_num)
      _ = 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have h34 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hpos.le _
  have hm := mul_le_mul_of_nonneg_right h14 h34
  linarith

end MainAux

theorem solution :
    ∃ F : (n : ℕ) → Fin n → Fin n → Fin n → ℤ,
      PolynomialTimeExplicit F ∧ ∀ n : ℕ, 0 < n →
        3 * (n : ℝ) - 11 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤
          (borderRank (complexify (F n)) : ℝ) := by
  refine ⟨explicitFamily, explicitFamily_polynomialTimeExplicit, ?_⟩
  intro n hn
  by_cases h16 : 16 ≤ n
  · exact ExplicitTensorBarrier694.Explicit.Supplement.theorem_3_5 n h16
  · exact (MainAux.small_bound n hn (by omega)).trans (by positivity)
