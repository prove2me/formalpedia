-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.ae_eq_smoothUnitBallExtensionGradCandidate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:33.115469+00:00
-- url     : https://prove2.me/submissions/9d792f46-e178-4671-a12b-90ca983685ad

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_8a.hex_92.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} :
    smoothUnitBallExtensionGradCandidate (d := d) ψ =ᵐ[volume]
      smoothUnitBallExtensionGrad (d := d) ψ := by
  have hs1 : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  have hs2 : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  have hs1' : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) 1 := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using hs1
  have hs2' : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : E) 2 := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using hs2
  filter_upwards [hs1', hs2'] with x hx1 hx2
  exact smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres (d := d) hx1 hx2
end DeGiorgi.SmoothApproximationInternal
