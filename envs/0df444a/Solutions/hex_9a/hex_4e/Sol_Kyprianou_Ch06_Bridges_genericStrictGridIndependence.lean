-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.genericStrictGridIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:55:57.800694+00:00
-- url     : https://prove2.me/submissions/e755afa8-698f-4ad7-bce7-84fdb555b470

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Theorems.hex_0a.hex_94.Thm_Kyprianou_Ch06_Bridges_genericRectangleIndependence

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Strict increasing time grids in Chapter 6 have independent increments in
the published stochastic-process API. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hprob : P Set.univ = 1)
    (hindep : ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
      StrictMono times →
      ∀ A : Fin n → Set E, (∀ i, MeasurableSet (A i)) →
        P {ω | ∀ i : Fin n,
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} =
        ∏ i : Fin n, P {ω |
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i})
    (n : Nat) (times : Fin (n + 1) → NNReal)
    (hstrict : StrictMono times) :
    ProbabilityTheory.iIndepFun
      (fun i : Fin n =>
        ProbabilityTheory.increment X (times i.castSucc) (times i.succ)) P := by
  apply Kyprianou.Ch06.Bridges.genericRectangleIndependence P hprob n
  intro A hA
  exact hindep n times hstrict A hA
