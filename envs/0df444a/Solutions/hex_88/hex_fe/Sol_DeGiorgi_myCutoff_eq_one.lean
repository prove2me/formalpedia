-- Prove2me | solution 1 for DeGiorgi.myCutoff_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:47:06.699675+00:00
-- url     : https://prove2.me/submissions/7e7143e9-228b-4da3-a6be-fdc904fae5a7

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∈ Metric.ball x₀ r) : myCutoff x₀ r R x = 1 := by
  unfold myCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.2 hrR)]
  have : ‖x - x₀‖ < r := by rwa [← dist_eq_norm, ← Metric.mem_ball]
  linarith
end DeGiorgi
