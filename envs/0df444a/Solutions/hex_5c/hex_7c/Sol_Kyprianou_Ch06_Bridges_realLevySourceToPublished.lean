-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realLevySourceToPublished
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:44:58.585543+00:00
-- url     : https://prove2.me/submissions/aa57c1fe-5aa3-4458-b544-96dbce9406b4

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Apply the proved component conversion to the published Chapter 6 source predicate. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ProbabilityTheory.IsLevyProcess (fun t w => if t = 0 then 0 else X t w) P := by
  rcases h with ⟨hm,hz,hl,hi,hr⟩
  exact Kyprianou.Ch06.realLevyComponentsToPublished P X hm hz hl hi hr
