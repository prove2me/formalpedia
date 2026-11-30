-- Prove2me | solution 1 for TwoSidedExp.DemandLimit.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:59.767896+00:00
-- url     : https://prove2.me/submissions/f6ebe36b-c395-4549-bbeb-c8678caaac98

import Mathlib
import Definitions.hex_d4.hex_45.Def_TwoSidedExp_DemandLimit_Setting

open Filter Topology MeasureTheory

open TwoSidedExp
open TwoSidedExp.DemandLimit

/-- Lemma 1, p. A4. -/
theorem solution (A B eps eps' : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heps : 0 < eps) (heps' : 0 < eps') :
    |A / (eps + A + B) - A / (eps' + A + B)| ≤
      A / (eps * eps') * |eps - eps'| := by
        have hp1 : 0 < eps + A + B := by linarith
        have hp2 : 0 < eps' + A + B := by linarith
        have h2 : A / (eps + A + B) - A / (eps' + A + B)
            = A * (eps' - eps) / ((eps + A + B) * (eps' + A + B)) := by
          field_simp
          ring
        rw [h2, abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos (mul_pos hp1 hp2), abs_sub_comm,
          div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_left (mul_nonneg hA (abs_nonneg _)) (mul_pos heps heps')
        apply mul_le_mul <;> linarith
