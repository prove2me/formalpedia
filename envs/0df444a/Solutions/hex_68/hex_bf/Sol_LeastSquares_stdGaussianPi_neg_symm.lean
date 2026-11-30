-- Prove2me | solution 1 for LeastSquares.stdGaussianPi_neg_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:57.795473+00:00
-- url     : https://prove2.me/submissions/6c09d32e-a715-45de-ac84-e12425c453b6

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
theorem _root_.solution (n : ℕ) :
    (stdGaussianPi n).map (fun w => -w) = stdGaussianPi n := by
  unfold stdGaussianPi
  -- Each gaussianReal 0 1 is neg-invariant, so the product measure is too
  have h_neg_inv : (Measure.pi fun _ : Fin n => gaussianReal (0 : ℝ) 1).IsNegInvariant :=
    Measure.pi.isNegInvariant _
  exact Measure.map_neg_eq_self _
end LeastSquares
