-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Metric.norm_le_mul_norm_div_of_bounded_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:37.885618+00:00
-- url     : https://prove2.me/submissions/fbd4ba62-e25e-4d32-8449-ba5d9afeee4e

import Mathlib
import Definitions.hex_44.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticGroupLawBoundedCommutator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric
namespace GlobalTheory.CompanionTheory.Metric
theorem _root_.solution {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {ψ : V → W} {R M : ℝ}
    (hd : DifferentiableOn ℂ ψ (ball (0 : V) R)) (h0 : ψ 0 = 0)
    (hM : ∀ x ∈ ball (0 : V) R, ‖ψ x‖ ≤ M) {x : V} (hx : x ∈ ball (0 : V) R) :
    ‖ψ x‖ ≤ M * ‖x‖ / R := by
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := M) hd (by
    intro y hy
    rw [mem_closedBall, h0, dist_zero_right]
    exact hM y hy) hx
  rw [h0, dist_zero_right, dist_zero_right] at h
  calc ‖ψ x‖ ≤ M / R * ‖x‖ := h
    _ = M * ‖x‖ / R := by ring
end GlobalTheory.CompanionTheory.Metric
