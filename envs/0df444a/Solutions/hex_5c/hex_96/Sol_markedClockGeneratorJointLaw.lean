-- Prove2me | solution 1 for markedClockGeneratorJointLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:26:06.937549+00:00
-- url     : https://prove2.me/submissions/a3443d73-633d-4646-950f-7453994739b7

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
theorem solution
    {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Z) [IsProbabilityMeasure Q]
    (pi : Z → Ω) (marks : Nat → Z → NNReal)
    (hm : ∀ i, Measurable (marks i))
    (hpi : Measure.map pi Q = P)
    (lam : Real)
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
      ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
      P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (B U : Set Ω) (hB : MeasurableSet B) (hU : MeasurableSet U)
    (p : ENNReal) (hind : P (B ∩ U) = P B * p)
    (j m : Nat)
    (C : Fin (j+1) → Set NNReal) (hC : ∀ i, MeasurableSet (C i))
    (A : Fin m → Set NNReal) (hA : ∀ i, MeasurableSet (A i)) :
    Q {z | pi z ∈ B ∧ (∀ i : Fin (j+1), marks i z ∈ C i) ∧
          pi z ∈ U ∧ (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | pi z ∈ B ∧ (∀ i : Fin (j+1), marks i z ∈ C i)} *
        p * (∏ i : Fin m, Q {z | marks i z ∈ A i}) := by
  have heq : {z : Z | pi z ∈ B ∧ (∀ i : Fin (j+1), marks i z ∈ C i) ∧
          pi z ∈ U ∧ (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      {z : Z | pi z ∈ B ∩ U ∧ (∀ i : Fin (j+1), marks i z ∈ C i) ∧
          (∀ i : Fin m, marks (j+1+i) z ∈ A i)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [heq, Kyprianou.Ch06.WorkerC.irregularMarkedSuffixGeneratorIndependenceWithExp
    P Q pi hpi marks hm lam hExp hMarkPath hIID j m (B ∩ U) (hB.inter hU) C hC A hA,
    hMarkPath (j+1) C (B ∩ U) hC (hB.inter hU),
    hMarkPath (j+1) C B hC hB, hind]
  ac_rfl
