-- Prove2me | solution 1 for P2M_LeastSquares_RegressionModel___nonneg_40a95a482bb4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:55.706057+00:00
-- url     : https://prove2.me/submissions/44cde08e-b7fd-4bb7-963b-178f89d0f9ba

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
variable {n : ℕ}
namespace LeastSquares
namespace RegressionModel
theorem _root_.solution (M : RegressionModel n X) : 0 ≤ M.σ :=
  le_of_lt M.hσ_pos
end RegressionModel
end LeastSquares
