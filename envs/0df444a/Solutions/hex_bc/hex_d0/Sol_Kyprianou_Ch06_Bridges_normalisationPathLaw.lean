-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.normalisationPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:44:50.320906+00:00
-- url     : https://prove2.me/submissions/bf09336e-a781-47e0-b70b-ee351b7e922e

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The time-zero modification preserves the law of the whole coordinate path by simultaneous almost-sure equality. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    Measure.map (fun w => fun t : NNReal => if t = 0 then 0 else X t w) P =
      Measure.map (fun w => fun t : NNReal => X t w) P := by
  apply Measure.map_congr
  filter_upwards [Kyprianou.Ch06.zeroTimeNormalisationAeEq P X h.2.1] with w hw
  funext t
  exact hw t
