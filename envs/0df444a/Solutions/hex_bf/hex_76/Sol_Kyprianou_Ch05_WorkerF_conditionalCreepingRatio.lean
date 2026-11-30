-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.conditionalCreepingRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:26.448384+00:00
-- url     : https://prove2.me/submissions/60d9b591-6f15-43f1-9587-5c0a768209c8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Normalise the creeping ratio by the killed crossing probability. -/
theorem solution
    (p H C : ℝ → ℝ) (d a η : ℝ) (hη : 0 < η)
    (hC : ∀ᶠ x in atTop, C x = η*H x)
    (hp : Tendsto (fun x => p x/H x) atTop (nhds (d*a))) :
    Tendsto (fun x => p x/C x) atTop (nhds (d*a/η)) := by
  have hl : Tendsto (fun x => (p x/H x)/η) atTop (nhds (d*a/η)) :=
    hp.div_const η
  apply hl.congr'
  filter_upwards [hC] with x hx
  rw [hx, div_div, mul_comm (H x) η]
