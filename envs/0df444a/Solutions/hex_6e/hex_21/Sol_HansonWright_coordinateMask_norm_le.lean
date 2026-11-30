-- Prove2me | solution 1 for HansonWright.coordinateMask_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:23.550035+00:00
-- url     : https://prove2.me/submissions/f962914d-76d4-4d41-8a26-933fd7d19a9a

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordinateMask s x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  calc
    ‖coordinateMask s x‖ ^ 2
        = ∑ i : Fin n, (coordinateMask s x i) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ i : Fin n, x i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi, sq_nonneg]
    _ = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
end HansonWright
