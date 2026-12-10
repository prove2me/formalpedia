-- Prove2me | solution 1 for Mata2024.Bridges.gAtRegularOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:36:34.933258+00:00
-- url     : https://prove2.me/submissions/75b820e9-8722-4452-9d2c-e2b10faefe5d

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (α r β : ℝ) (w : ℝ → ℝ)
    (h : ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0) : g M α r β w 0 = β := by
  unfold g
  have H (f : ℝ → ℝ) : Hres M α 0 f 0 = 0 := by
    unfold Hres occupation
    calc
      _ = ∫ (_ : Ω), (0:ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [h] with ω ho
        rw [ho]
        simp only [not_lt_zero',if_false,integral_zero]
      _ = 0 := integral_zero Ω ℝ
  rw [H,sub_zero]
