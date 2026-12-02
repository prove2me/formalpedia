-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exists_shellSubPsi_fderiv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:38.138837+00:00
-- url     : https://prove2.me/submissions/bc918a60-3316-421c-9056-e6bb798ddbe6

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_5a.hex_2b.Thm_DeGiorgi_SmoothApproximationInternal_isCompact_sphereOneControl
import Theorems.hex_95.hex_09.Thm_DeGiorgi_SmoothApproximationInternal_exists_fderiv_bound_on_compact
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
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
      ∀ x ∈ sphereOneControl (d := d),
        ‖fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - ψ y) x‖ ≤ C := by
  let f : E → ℝ := fun y => unitBallShellFormula (d := d) ψ y - ψ y
  have hsubset : sphereOneControl (d := d) ⊆ {x : E | x ≠ 0} := by
    intro x hx
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  rcases exists_fderiv_bound_on_compact (d := d)
      (f := f) (K := sphereOneControl (d := d)) (U := {x : E | x ≠ 0})
      isCompact_sphereOneControl hsubset
      (fun x hx =>
        ((contDiffAt_unitBallShellFormula (d := d) hψ hx).of_le (by norm_num)).sub
          ((hψ.contDiffAt).of_le (by norm_num))) with ⟨C, hC_nonneg, hC⟩
  exact ⟨C, hC_nonneg, hC⟩
end DeGiorgi.SmoothApproximationInternal
