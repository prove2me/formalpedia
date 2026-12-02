-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_shellFormula_fderiv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:38.617531+00:00
-- url     : https://prove2.me/submissions/516c0968-8eeb-4b93-8fea-64d4b9b21b12

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_92.hex_26.Thm_DeGiorgi_SmoothApproximationInternal_isCompact_sphereTwoControl
import Theorems.hex_95.hex_09.Thm_DeGiorgi_SmoothApproximationInternal_exists_fderiv_bound_on_compact
import Theorems.hex_0f.hex_71.Thm_DeGiorgi_SmoothApproximationInternal_contDiffAt_unitBallShellFormula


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
      ∀ x ∈ sphereTwoControl (d := d),
        ‖fderiv ℝ (unitBallShellFormula (d := d) ψ) x‖ ≤ C := by
  have hsubset : sphereTwoControl (d := d) ⊆ {x : E | x ≠ 0} := by
    intro x hx
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  rcases exists_fderiv_bound_on_compact (d := d)
      (f := unitBallShellFormula (d := d) ψ) (K := sphereTwoControl (d := d))
      (U := {x : E | x ≠ 0}) isCompact_sphereTwoControl hsubset
      (fun x hx => (contDiffAt_unitBallShellFormula (d := d) hψ hx).of_le (by norm_num))
      with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, hC⟩
end DeGiorgi.SmoothApproximationInternal
