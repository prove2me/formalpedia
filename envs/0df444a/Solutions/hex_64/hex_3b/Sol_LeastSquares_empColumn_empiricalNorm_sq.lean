-- Prove2me | solution 1 for LeastSquares.empColumn_empiricalNorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:59.994168+00:00
-- url     : https://prove2.me/submissions/b3263c0f-1e08-4c02-b40a-606a2ca52430

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (empiricalNorm n (empColumn x j))^2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (empColumn x j i)^2 := by
  exact empiricalNorm_sq n (empColumn x j)
end LeastSquares
