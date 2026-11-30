-- Prove2me | solution 1 for LeastSquares.innerProductProcess_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:43:59.003844+00:00
-- url     : https://prove2.me/submissions/d075a96d-6838-4ae5-a6dc-6443e16284d1

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (v₁ v₂ : EmpiricalSpace n) (w : Fin n → ℝ) :
    innerProductProcess n v₁ w - innerProductProcess n v₂ w =
    innerProductProcess n (v₁ - v₂) w := by
  unfold innerProductProcess
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  -- (v₁ - v₂) i = v₁ i - v₂ i by definition of EmpiricalSpace.Sub
  have h_sub : (v₁ - v₂) i = v₁ i - v₂ i := rfl
  rw [h_sub]
  ring
end LeastSquares
