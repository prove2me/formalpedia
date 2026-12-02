-- Prove2me | solution 1 for DeGiorgi.ball_subset_unitBall_of_mem_halfBall_of_le_eighth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:16.799412+00:00
-- url     : https://prove2.me/submissions/9bb41503-e2e6-4dc6-bb6b-29feda6d879f

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_d0.hex_48.Thm_DeGiorgi_closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hR : R ≤ (1 / 8 : ℝ)) :
    Metric.ball x₀ R ⊆ Metric.ball (0 : E) 1 :=
  (Metric.ball_subset_closedBall.trans
    (closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth hx₀ hR))
end DeGiorgi
