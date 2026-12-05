-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualCompetingComponentWholePathsIndependentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:16.956062+00:00
-- url     : https://prove2.me/submissions/526798fa-9107-4495-ac50-8cf5af008753

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_51.hex_b9.Thm_Kyprianou_Ch08_StageB_originalSpectrallyNegativeComponentAvramRepresentativeV1
import Theorems.hex_99.hex_f3.Thm_Kyprianou_Ch08_StageB_actualComponentsIndependentFiniteObservationsV1
import Theorems.hex_88.hex_b0.Thm_Kyprianou_Ch08_StageB_independentFiniteObservationsGiveWholePathsV1
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (triples : Fin n → ProbabilityTheory.LevyKhintchineTriple)
    (hC : HasIndependentCompetingLevyComponents P n C D triples) :
    iIndepFun (fun i w t => C.component i t w) P := by
  choose F A hA hν hc hσ using
    (fun i => originalSpectrallyNegativeComponentAvramRepresentativeV1 P (C.component i)
      (triples i) (hC.2.1 i).1 (hC.2.1 i).2.1 (hC.2.1 i).2.2)
  let Y : Fin n → Ω → ℝ≥0 → ℝ := fun i w t => (A i).X t w
  have hm (i : Fin n) (t : ℝ≥0) : Measurable (fun w => Y i w t) :=
    ((A i).adapted t).mono ((F i).le t) le_rfl
  have hfin (m : ℕ) (ts : Fin m → ℝ≥0) :
      iIndepFun (fun (i : Fin n) (w : Ω) (j : Fin m) => Y i w (ts j)) P := by
    apply (actualComponentsIndependentFiniteObservationsV1 P D n m C triples hC ts).congr
    intro i
    filter_upwards [hA i] with w hw
    exact funext (fun j => (hw (ts j)).symm)
  apply (independentFiniteObservationsGiveWholePathsV1 P Y hm hfin).congr
  intro i
  filter_upwards [hA i] with w hw
  exact funext hw
