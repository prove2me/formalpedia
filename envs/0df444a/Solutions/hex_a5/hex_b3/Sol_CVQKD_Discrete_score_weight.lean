-- Prove2me | solution 1 for CVQKD.Discrete.score_weight
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:58.34348+00:00
-- url     : https://prove2.me/submissions/1c834e83-da6f-49d9-a025-581bc4fed4de

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

/-! Weighted Bessel synthesis and disjoint coefficient errors. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
open scoped NNReal
variable {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {μ : Measure X} {ν : Measure Y}

theorem solution (k : ℕ) {D J j a : ℝ} {w : ℂ}
    (hD : 0 < D) (hw : ‖w‖ ^ 2 * D ^ (k + 4) = 1)
    (hj : j * D ^ 4 = J ^ 2) (hcut : 1 ≤ a * (J ^ 2 * D ^ k)) :
    ‖w‖ ^ 2 ≤ a * j := by
  apply le_of_mul_le_mul_right _ (pow_pos hD (k+4))
  rw [hw]
  calc
    _ ≤ _ := hcut
    _ = _ := by rw [← hj, pow_add]; ring
