-- Prove2me | solution 1 for DeGiorgi.closedBall_ae_eq_ball_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:25.81672+00:00
-- url     : https://prove2.me/submissions/acca2c86-0aa8-48f6-9eb4-e4fd49cae34d

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution (x : E) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x r =ᵐ[volume] Metric.ball x r := by
  by_cases hd : d = 0
  · subst hd
    have hball : Metric.ball x r = Set.univ := by
      ext y
      have hyx : y = x := Subsingleton.elim _ _
      simp [Metric.mem_ball, hyx, hr]
    have hclosed : Metric.closedBall x r = Set.univ := by
      ext y
      have hyx : y = x := Subsingleton.elim _ _
      simp [Metric.mem_closedBall, hyx, hr.le]
    simp [hball, hclosed]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) <| by
      simpa [finrank_euclideanSpace] using hdpos
    refine (ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall ?_
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    simpa using le_of_eq (Measure.addHaar_closedBall_eq_addHaar_ball (μ := volume) x r)
end DeGiorgi
