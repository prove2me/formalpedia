-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.completeProductMarkExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:55:23.428799+00:00
-- url     : https://prove2.me/submissions/17ed50a8-20f8-4799-a8b0-2e36c7f5a741

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch06_WorkerC_independentExponentialMarkProduct
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Complete the independent mark extension while preserving the projection and all cylinder laws. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (lambda : Real) (hl : 0 < lambda) :
    ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
      letI : MeasurableSpace OmegaExt := mExt
      ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
        (marks : Nat → OmegaExt → NNReal),
        IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧ Measure.map pi Q = P ∧
        (∀ i, Measurable (marks i)) ∧
        (∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} =
          ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, marks i z ∈ A i} =
            ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
          (∀ i, MeasurableSet (A i)) → MeasurableSet B →
          Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
            P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) := by
  classical
  obtain ⟨R,hR,hpi,ht,hi,hind⟩ :=
    Kyprianou.Ch06.WorkerC.independentExponentialMarkProduct P lambda hl
  letI : IsProbabilityMeasure R := hR
  let E := NullMeasurableSpace (Omega × (Nat → NNReal)) R
  let Q := R.completion
  let pi : E → Omega := Prod.fst
  let M : Nat → E → NNReal := fun i w => w.2 i
  have hp : IsProbabilityMeasure Q := ⟨by change R univ = 1; exact hR.measure_univ⟩
  have hm : Measurable pi := measurable_fst.nullMeasurable.measurable'
  refine ⟨E,inferInstance,Q,pi,M,hp,inferInstance,hm,?_,?_,?_,?_,?_⟩
  · ext B hB
    rw [Measure.map_apply hm hB,← hpi,Measure.map_apply measurable_fst hB]
    rfl
  · intro i
    exact ((measurable_pi_apply i).comp measurable_snd).nullMeasurable.measurable'
  · exact ht
  · exact hi
  · exact hind
