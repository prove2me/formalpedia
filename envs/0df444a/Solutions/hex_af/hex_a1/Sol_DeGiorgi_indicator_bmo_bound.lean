-- Prove2me | solution 1 for DeGiorgi.indicator_bmo_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:18:17.215827+00:00
-- url     : https://prove2.me/submissions/01b676dd-b17a-4a37-a0b2-19464c2dd4be

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {r M : ℝ}
    (hu_bmo : ∀ (z : E) (s : ℝ), 0 < s → Metric.closedBall z s ⊆ Metric.ball x₀ r →
      (⨍ x in Metric.ball z s, ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) ≤ M)
    (z : E) (s : ℝ) (hs : 0 < s) (hzs : Metric.closedBall z s ⊆ Metric.ball x₀ r) :
    (⨍ x in Metric.ball z s,
      ‖(Metric.ball x₀ r).indicator u x -
        ⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume‖ ∂volume) ≤
      M := by
  have hball : Metric.ball z s ⊆ Metric.ball x₀ r := by
    exact Set.Subset.trans ball_subset_closedBall hzs
  have havg :
      (⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume) =
        ⨍ y in Metric.ball z s, u y ∂volume := by
    apply MeasureTheory.setAverage_congr_fun isOpen_ball.measurableSet
    filter_upwards with y
    intro hy
    simp [hball hy]
  have hosc :
      (⨍ x in Metric.ball z s,
        ‖(Metric.ball x₀ r).indicator u x -
          ⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume‖ ∂volume) =
        (⨍ x in Metric.ball z s, ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) := by
    apply MeasureTheory.setAverage_congr_fun isOpen_ball.measurableSet
    filter_upwards with x
    intro hx
    simp [hball hx, havg]
  rw [hosc]
  exact hu_bmo z s hs hzs
end DeGiorgi
