-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_fderiv_bound_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:02.928155+00:00
-- url     : https://prove2.me/submissions/3f03680e-2894-4887-9dbd-b64b7cdd5ce4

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
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C := by
  have hcontU : ContinuousOn (fun x => fderiv ℝ f x) U := by
    intro x hx
    exact ((hcd x hx).continuousAt_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)).continuousWithinAt
  rcases IsCompact.exists_bound_of_continuousOn hK (hcontU.mono hKU) with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left _ _)
end DeGiorgi.SmoothApproximationInternal
