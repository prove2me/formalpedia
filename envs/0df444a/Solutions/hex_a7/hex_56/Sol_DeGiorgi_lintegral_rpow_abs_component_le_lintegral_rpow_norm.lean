-- Prove2me | solution 1 for DeGiorgi.lintegral_rpow_abs_component_le_lintegral_rpow_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:10.622361+00:00
-- url     : https://prove2.me/submissions/7818e845-38fa-4062-9a1d-2367ab775145

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal
omit [NeZero d]
set_option maxHeartbeats 800000
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 0 < p) {F : E → E} (i : Fin d) {μ : Measure E} :
    ∫⁻ x, (ENNReal.ofReal |F x i|) ^ p ∂μ ≤
      ∫⁻ x, (ENNReal.ofReal ‖F x‖) ^ p ∂μ := by
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ hp.le
  exact ENNReal.ofReal_le_ofReal (by
    simpa using PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (x := F x) (i := i))
end DeGiorgi
