-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_linear_rule_beats_one_vs_rest_separability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:15:14.673776+00:00
-- url     : https://prove2.me/submissions/f4e27768-ecb4-4437-9574-63b826356730

import Mathlib

theorem solution :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Fin 3),
      -- separable by a multi-class linear decision rule (4)
      (∃ (w b : Fin 3 → ℝ), ∀ i m, m ≠ y i → w m * x i + b m < w (y i) * x i + b (y i)) ∧
      -- but the one-versus-rest problem for class 1 is not linearly separable
      ¬ ∃ (a c : ℝ), ∀ i, (y i = 1 → 0 < a * x i + c) ∧ (y i ≠ 1 → a * x i + c < 0) := by
  refine ⟨![-1, 0, 1], ![0, 1, 2], ⟨![-1, 0, 1], ![0, 1 / 2, 0], ?_⟩, ?_⟩
  · intro i m hm
    fin_cases i <;> fin_cases m <;> simp at hm ⊢ <;> norm_num
  · rintro ⟨a, c, h⟩
    have h0 := (h 0).2 (by decide)
    have h1 := (h 1).1 rfl
    have h2 := (h 2).2 (by decide)
    simp at h0 h1 h2
    linarith
