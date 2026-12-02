-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_norm_bound_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:33.397157+00:00
-- url     : https://prove2.me/submissions/c1b83c1d-5e20-45c2-9c5e-d5d6ba467ca9

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {f : E → ℝ} {K U : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hcont : ContinuousOn f U) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by
  rcases IsCompact.exists_bound_of_continuousOn hK (hcont.mono hKU) with ⟨C, hC⟩
  refine ⟨max C 0, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left _ _)
end DeGiorgi.SmoothApproximationInternal
