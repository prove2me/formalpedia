-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.competingReserveRightContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:52.39533+00:00
-- url     : https://prove2.me/submissions/fb17b466-fd85-49f3-9e40-d6645b820c93

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (x : ℝ) (w : Ω)
    (hCad : ∀ i : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component i t w))
    (t : ℝ≥0) :
    ContinuousWithinAt (fun s => shifted C.total x s w) (Ici t) t := by
  have hc : Tendsto (fun _ : ℝ≥0 => x) (𝓝[Ici t] t) (𝓝 x) := tendsto_const_nhds
  have hs := tendsto_finsetSum Finset.univ
    (fun j _ => (hCad j t).1 : ∀ j : Fin n, j ∈ Finset.univ →
      Tendsto (fun s => C.component j s w) (𝓝[Ici t] t) (𝓝 (C.component j t w)))
  simpa only [ContinuousWithinAt,shifted,C.pathSum] using hc.add hs
