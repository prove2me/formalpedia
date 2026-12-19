-- Prove2me | solution 1 for DerivativeChainContinuation.bounded_odd_error_deriv
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:53:47.506204+00:00
-- url     : https://prove2.me/submissions/14a85c52-d04e-4925-98ad-a332218011f3

import Mathlib
import Definitions.hex_fb.hex_6b.Def_DerivativeChainContinuation_BoundedOddError
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation



theorem bounded_odd_error_norm (H : ℂ → ℂ) (M : ℝ)
    (hH : ∀ t : ℂ,‖t‖ < 2 → ‖H t‖ ≤ M) (w : ℂ) (hw : ‖w‖ ≤ 7/5) :
    ‖oddHolomorphicError H w‖ ≤ (7/5)*M := by
  have ht : ‖w^2‖ < 2 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  exact (norm_mul w (H (w^2))).le.trans
    (mul_le_mul hw (hH _ ht) (norm_nonneg _) (by norm_num))

theorem bounded_odd_error_differentiable (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 2)) (w : ℂ) (hw : ‖w‖ ≤ 7/5) :
    DifferentiableAt ℂ (oddHolomorphicError H) w := by
  have ht : w^2 ∈ Metric.ball (0:ℂ) 2 := by
    rw [Metric.mem_ball,dist_zero_right,norm_pow]
    nlinarith [norm_nonneg w]
  exact differentiableAt_id.mul
    ((hH.differentiableAt (Metric.isOpen_ball.mem_nhds ht)).comp w (differentiableAt_id.pow 2))






end DerivativeChainContinuation

theorem solution (H : ℂ → ℂ) (M : ℝ)
    (hhol : DifferentiableOn ℂ H (Metric.ball 0 2))
    (hH : ∀ t : ℂ,‖t‖ < 2 → ‖H t‖ ≤ M) (w : ℂ) (hw : ‖w‖^2 ≤ 5/3) :
    ‖deriv (oddHolomorphicError H) w‖ ≤ 28*M := by
  have hw' : ‖w‖ ≤ 13/10 := by nlinarith [norm_nonneg w]
  have hball : ∀ u ∈ Metric.ball w (1/10:ℝ), ‖u‖ ≤ 7/5 := by
    intro u hu
    have hd : ‖u-w‖ < 1/10 := by simpa only [Metric.mem_ball,dist_eq_norm] using hu
    have hn := norm_le_norm_sub_add u w
    linarith
  have hd : DifferentiableOn ℂ (oddHolomorphicError H) (Metric.ball w (1/10:ℝ)) := by
    intro u hu
    exact (bounded_odd_error_differentiable H hhol u (hball u hu)).differentiableWithinAt
  have hm : Set.MapsTo (oddHolomorphicError H) (Metric.ball w (1/10:ℝ))
      (Metric.closedBall (oddHolomorphicError H w) ((14/5)*M)) := by
    intro u hu
    rw [Metric.mem_closedBall,dist_eq_norm]
    have h1 := bounded_odd_error_norm H M hH u (hball u hu)
    have h2 := bounded_odd_error_norm H M hH w (by linarith)
    have hn := norm_sub_le (oddHolomorphicError H u) (oddHolomorphicError H w)
    linarith
  have hh := Complex.norm_deriv_le_div_of_mapsTo_ball hd hm (by norm_num : (0:ℝ) < 1/10)
  convert hh using 1; ring
