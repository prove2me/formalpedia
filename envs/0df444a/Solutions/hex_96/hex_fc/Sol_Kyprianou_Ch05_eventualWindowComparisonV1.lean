-- Prove2me | solution 1 for Kyprianou.Ch05.eventualWindowComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:16:33.189931+00:00
-- url     : https://prove2.me/submissions/2c424ad6-a9ad-4156-b167-1d5e8f1bcab8

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Two real functions with common limit are eventually within epsilon. -/
theorem solution
    {ι : Type} (l : Filter ι) (A W : ι → Real) (L : Real)
    (hA : Tendsto A l (nhds L)) (hW : Tendsto W l (nhds L))
    (ε : Real) (hε : 0 < ε) :
    ∀ᶠ x in l, W x - ε ≤ A x ∧ A x ≤ W x + ε := by
  have hd : Tendsto (fun x => W x - A x) l (nhds (0 : Real)) := by
    simpa only [sub_self] using hW.sub hA
  filter_upwards [(Metric.tendsto_nhds.mp hd) ε hε] with x hx
  have hh : |W x - A x| < ε := by simpa only [Real.dist_eq, sub_zero] using hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  constructor <;> linarith
