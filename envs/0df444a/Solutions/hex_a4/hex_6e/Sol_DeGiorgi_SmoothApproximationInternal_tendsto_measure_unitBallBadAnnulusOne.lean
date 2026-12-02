-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.tendsto_measure_unitBallBadAnnulusOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:31.984167+00:00
-- url     : https://prove2.me/submissions/331c2467-46f8-4813-a3a8-afde498a9d21

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_84.hex_16.Thm_DeGiorgi_SmoothApproximationInternal_measurableSet_unitBallBadAnnulusOne
import Theorems.hex_7d.hex_9d.Thm_DeGiorgi_SmoothApproximationInternal_unitBallBadAnnulusOne_antitone
import Theorems.hex_71.hex_9d.Thm_DeGiorgi_SmoothApproximationInternal_measure_unitBallBadAnnulusOne_lt_top
import Theorems.hex_b7.hex_b6.Thm_DeGiorgi_SmoothApproximationInternal_iInter_unitBallBadAnnulusOne_eq_sphere

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution :
    Tendsto (fun n => volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := by
  have h :=
    tendsto_measure_iInter_atTop
      (μ := volume)
      (s := fun n : ℕ => unitBallBadAnnulusOne (d := d) (unitBallApproxEps n))
      (fun n => (measurableSet_unitBallBadAnnulusOne (d := d) _).nullMeasurableSet)
      unitBallBadAnnulusOne_antitone
      ⟨0, (measure_unitBallBadAnnulusOne_lt_top (d := d) 0).ne⟩
  have hsphere_zero : volume (Metric.sphere (0 : E) 1) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 1)
  rw [iInter_unitBallBadAnnulusOne_eq_sphere (d := d), hsphere_zero] at h
  simpa [Function.comp_def] using h
end DeGiorgi.SmoothApproximationInternal
