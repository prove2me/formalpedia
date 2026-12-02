-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.tendsto_measure_unitBallBadAnnulusTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:32.610147+00:00
-- url     : https://prove2.me/submissions/87350463-058f-4aa3-b06c-28e874bd7d86

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_d1.hex_20.Thm_DeGiorgi_SmoothApproximationInternal_measurableSet_unitBallBadAnnulusTwo
import Theorems.hex_cf.hex_f6.Thm_DeGiorgi_SmoothApproximationInternal_unitBallBadAnnulusTwo_antitone
import Theorems.hex_48.hex_4e.Thm_DeGiorgi_SmoothApproximationInternal_measure_unitBallBadAnnulusTwo_lt_top
import Theorems.hex_ad.hex_70.Thm_DeGiorgi_SmoothApproximationInternal_iInter_unitBallBadAnnulusTwo_eq_sphere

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
    Tendsto (fun n => volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)))
      atTop (nhds 0) := by
  have h :=
    tendsto_measure_iInter_atTop
      (μ := volume)
      (s := fun n : ℕ => unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n))
      (fun n => (measurableSet_unitBallBadAnnulusTwo (d := d) _).nullMeasurableSet)
      unitBallBadAnnulusTwo_antitone
      ⟨0, (measure_unitBallBadAnnulusTwo_lt_top (d := d) 0).ne⟩
  have hsphere_zero : volume (Metric.sphere (0 : E) 2) = 0 := by
    simpa using (Measure.addHaar_sphere (μ := (volume : Measure E)) (x := (0 : E)) 2)
  rw [iInter_unitBallBadAnnulusTwo_eq_sphere (d := d), hsphere_zero] at h
  simpa [Function.comp_def] using h
end DeGiorgi.SmoothApproximationInternal
