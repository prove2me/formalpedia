-- Prove2me | solution 1 for LeastSquares.empiricalNorm_smul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:12.883089+00:00
-- url     : https://prove2.me/submissions/7c10c838-5981-448c-a068-7388f2b4f184

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_77.hex_df.Thm_LeastSquares_empiricalNorm_smul

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (α : ℝ) (hα : 0 ≤ α) (f : Fin n → ℝ) :
    empiricalNorm n (α • f) = α * empiricalNorm n f := by
  rw [empiricalNorm_smul, abs_of_nonneg hα]
end LeastSquares
