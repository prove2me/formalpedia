-- Prove2me | solution 1 for DeGiorgi.exactUnitBallExtensionGrad_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:31.936903+00:00
-- url     : https://prove2.me/submissions/c82f0791-2b27-4216-a30d-d8ca4bb2a06c

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
import Theorems.hex_59.hex_f0.Thm_DeGiorgi_SmoothApproximationInternal_ae_eq_exactUnitBallExtensionGrad
import Theorems.hex_f9.hex_41.Thm_DeGiorgi_SmoothApproximationInternal_fderiv_unitBallExtension_eq_zero_of_norm_gt_two
import Theorems.hex_cc.hex_af.Thm_DeGiorgi_norm_fderiv_eq_norm_partials_local
import Theorems.hex_a3.hex_b0.Thm_DeGiorgi_smooth_unitBallExtension_W1p_estimate


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal
set_option maxHeartbeats 1600000
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          C_unitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) := by
  have hψ_smooth1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by simp)
  have hest := smooth_unitBallExtension_W1p_estimate (d := d) (p := p) hp.le hψ_smooth1
  have hgrad_ae :
      exactUnitBallExtensionGrad (d := d) ψ =ᵐ[volume]
        smoothUnitBallExtensionGrad (d := d) ψ := by
    simpa [exactUnitBallExtensionGrad] using
      (ae_eq_exactUnitBallExtensionGrad (d := d) (ψ := ψ))
  have hgrad_norm_ae :
      (fun x => (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p) =ᵐ[volume]
        (fun x =>
          (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) := by
    filter_upwards [hgrad_ae] with x hx
    -- hx : exactUnitBallExtensionGrad ψ x = smoothUnitBallExtensionGrad ψ x
    -- Goal: ‖exactGrad ψ x‖ = ‖fderiv (unitBallExtension ψ) x‖
    -- smoothGrad uses fderiv, and norm_fderiv_eq_norm_partials_local converts
    congr 1
    rw [hx, smoothUnitBallExtensionGrad, norm_fderiv_eq_norm_partials_local (d := d)]
  have hs2 : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  have hderiv_support_ae :
      (fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) =ᵐ[volume]
        (Metric.ball (0 : E) 2).indicator
          (fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) := by
    have hae2 : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.sphere (0 : E) 2 := by
      rw [ae_iff]; simpa [Metric.sphere, dist_zero_right] using hs2
    filter_upwards [hae2] with x hx
    by_cases hball : x ∈ Metric.ball (0 : E) 2
    · simp [hball]
    · have hnorm : 2 ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hball
        linarith
      have hgt2 : 2 < ‖x‖ := by
        exact lt_of_le_of_ne hnorm (fun hEq =>
          hx (by rw [Metric.mem_sphere, dist_zero_right]; exact hEq.symm))
      have hzero :
          fderiv ℝ (unitBallExtension (d := d) ψ) x = 0 := by
        simpa using fderiv_unitBallExtension_eq_zero_of_norm_gt_two (d := d) (ψ := ψ) hgt2
      simp [Set.indicator, hball, hzero, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < p)]
  calc
    ∫⁻ x, (ENNReal.ofReal ‖exactUnitBallExtensionGrad (d := d) ψ x‖) ^ p ∂volume
        = ∫⁻ x, (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p ∂volume := by
            exact lintegral_congr_ae hgrad_norm_ae
    _ = ∫⁻ x, (Metric.ball (0 : E) 2).indicator
          (fun x => (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p) x
          ∂volume := by
          exact lintegral_congr_ae hderiv_support_ae
    _ = ∫⁻ x in Metric.ball (0 : E) 2,
          (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) ψ) x‖) ^ p ∂volume := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          C_unitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) := by
          simpa [C_unitBallExtensionGrad] using hest.2
end DeGiorgi
