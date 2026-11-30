-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.prmFiniteNaturalDisjointIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:51.419194+00:00
-- url     : https://prove2.me/submissions/48a981f6-50ee-4f35-b72d-496598648a95


import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Disjoint Chapter 2 measure-valued count independence transports under the measurable natural-count map; finite sets retain their exact Poisson count laws. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (R : Ω → Measure E)
    (h : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m R)
    (k : Nat) (A : Fin k → Set E)
    (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ProbabilityTheory.iIndepFun (fun i w => Nat.floor (R w (A i)).toReal) P := by
  have hi := h.1.2.2.2.2 A hA hdis
  exact hi.comp (fun _ => fun z : ENNReal => Nat.floor z.toReal)
    (fun _ => Nat.measurable_floor.comp ENNReal.measurable_toReal)
