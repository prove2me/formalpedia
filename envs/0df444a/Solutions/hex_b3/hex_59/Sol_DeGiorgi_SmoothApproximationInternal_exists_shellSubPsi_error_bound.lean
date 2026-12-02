-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_shellSubPsi_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:40.750621+00:00
-- url     : https://prove2.me/submissions/91702751-3ec1-4da6-9bb5-f6bc8b2b0287

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_97.hex_8b.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellSubPsi_fderiv_bound
import Theorems.hex_d5.hex_48.Thm_DeGiorgi_SmoothApproximationInternal_shellSubPsi_error_bound_at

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
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) →
        ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * unitBallApproxEps n := by
  rcases exists_shellSubPsi_fderiv_bound (d := d) hψ with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, fun n x hx => shellSubPsi_error_bound_at (d := d) hψ hC_nonneg hC hx⟩
end DeGiorgi.SmoothApproximationInternal
