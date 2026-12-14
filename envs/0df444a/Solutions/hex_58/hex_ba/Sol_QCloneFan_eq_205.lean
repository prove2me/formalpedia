-- Prove2me | solution 1 for QCloneFan.eq_205
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:30.557934+00:00
-- url     : https://prove2.me/submissions/05e30630-646e-4873-beaf-af5cf5e435ec

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

open QCloneFan Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

theorem solution :
    let Fopt : ℕ → ℝ := fun d => 1 / d + (d - 2 + Real.sqrt ((d : ℝ) ^ 2 + 4 * d - 4)) / (4 * d)
    Fopt 2 = 1 / 2 + 1 / Real.sqrt 8 ∧ Fopt 3 = (5 + Real.sqrt 17) / 12 ∧
    ∀ d : ℕ, 2 ≤ d → Fopt d > ((d : ℝ) + 3) / (2 * ((d : ℝ) + 1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · norm_num
    rw [← one_div, div_eq_div_iff (by norm_num) (by positivity), ← sq,
      Real.sq_sqrt (by norm_num), one_mul]
  · norm_num
    ring
  · intro d hd
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have hr : 0 ≤ (d : ℝ) ^ 2 + 4 * d - 4 := by linarith [sq_nonneg (d : ℝ)]
    have hlt : (d : ℝ) ^ 2 + 3 * d - 2 <
        (d + 1 : ℝ) * Real.sqrt ((d : ℝ) ^ 2 + 4 * d - 4) := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [mul_pow, Real.sq_sqrt hr]
      -- The difference of the squares is 8(d - 1).
      have hd1 : (1 : ℝ) < d := by linarith
      linear_combination 8 * hd1
    generalize Real.sqrt ((d : ℝ) ^ 2 + 4 * d - 4) = s at hlt ⊢
    field_simp
    linear_combination 2 * hlt
