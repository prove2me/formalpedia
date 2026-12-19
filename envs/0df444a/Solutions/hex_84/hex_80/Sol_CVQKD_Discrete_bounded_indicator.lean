-- Prove2me | solution 1 for CVQKD.Discrete.bounded_indicator
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:50.660315+00:00
-- url     : https://prove2.me/submissions/a99dc444-d6f9-4fbb-b920-9de62e366798

import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_89.hex_36.Def_CVQKD_Discrete_Assembly_WaveCost
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open MeasureTheory.Measure
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

theorem solution {F : X → Wave n} (hf : boundedRows μ L F)
    {G : Set X} (hg : MeasurableSet G) : boundedRows μ L (G.indicator F) := by
  obtain ⟨hm,c,hc⟩ := hf
  refine ⟨?_,|c|,?_⟩
  · have hh := AEStronglyMeasurable.indicator hm
      (show MeasurableSet {p : X × Outcome n | p.1 ∈ G} from measurable_fst hg)
    exact hh.congr (Eventually.of_forall fun p => by
      by_cases h : p.1 ∈ G <;> simp [Set.indicator,h])
  · filter_upwards [hc] with x hx
    intro U r y
    by_cases h : x ∈ G
    · rw [Set.indicator_of_mem h]
      exact (hx U r y).trans (le_abs_self c)
    · rw [Set.indicator_of_notMem h]
      simp [rotatedRow]
