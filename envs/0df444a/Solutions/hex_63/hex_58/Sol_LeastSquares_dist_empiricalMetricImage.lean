-- Prove2me | solution 1 for LeastSquares.dist_empiricalMetricImage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:10.290745+00:00
-- url     : https://prove2.me/submissions/6d5dfff9-77ff-48b9-8c09-70828265d6cb

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution {X : Type*} (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    dist (empiricalMetricImage n x g₁) (empiricalMetricImage n x g₂) =
    empiricalNorm n (fun i => g₁ (x i) - g₂ (x i)) := by
  rfl
end LeastSquares
