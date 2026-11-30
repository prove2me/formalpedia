-- Prove2me | solution 1 for LeastSquares.empiricalDist_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:36.288647+00:00
-- url     : https://prove2.me/submissions/07b01b2a-5887-4493-8c60-52878ebd9fa4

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
theorem _root_.solution (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    empiricalDist n x g₁ g₂ = empiricalDist n x g₂ g₁ := by
  unfold empiricalDist empiricalNorm
  congr 1
  apply congr_arg
  congr 1
  ext i
  ring
end LeastSquares
