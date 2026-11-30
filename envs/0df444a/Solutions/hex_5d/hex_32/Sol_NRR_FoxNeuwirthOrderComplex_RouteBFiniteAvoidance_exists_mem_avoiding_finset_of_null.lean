-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.exists_mem_avoiding_finset_of_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:56.627666+00:00
-- url     : https://prove2.me/submissions/828f44d2-acfe-45a2-a9f8-073d1a3f58f5

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
import Theorems.hex_ff.hex_0d.Thm_NRR_FoxNeuwirthOrderComplex_RouteBFiniteAvoidance_measure_iUnion_finset_null

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
open MeasureTheory
variable {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
namespace NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
theorem _root_.solution
    (μ : Measure E)
    (bad : ι → Set E)
    (indices : Finset ι)
    (goodRegion : Set E)
    (hgood : μ goodRegion ≠ 0)
    (hnull : ∀ i ∈ indices, μ (bad i) = 0) :
    ∃ x ∈ goodRegion, ∀ i ∈ indices, x ∉ bad i := by
  classical
  let badUnion : Set E := ⋃ i : {i // i ∈ indices}, bad i.1
  have hbadUnion : μ badUnion = 0 := by
    dsimp [badUnion]
    exact measure_iUnion_finset_null μ bad indices hnull
  by_contra h
  push Not at h
  have hsubset : goodRegion ⊆ badUnion := by
    intro x hx
    by_contra hxUnion
    have havoid : ∀ i ∈ indices, x ∉ bad i := by
      intro i hi hxi
      exact hxUnion (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
    obtain ⟨i, hi, hxi⟩ := h x hx
    exact havoid i hi hxi
  have hzero : μ goodRegion = 0 :=
    measure_mono_null hsubset hbadUnion
  exact hgood hzero
end NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
