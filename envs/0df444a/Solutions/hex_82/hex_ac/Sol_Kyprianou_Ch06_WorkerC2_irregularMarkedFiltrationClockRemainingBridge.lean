-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.irregularMarkedFiltrationClockRemainingBridge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T19:36:02.388857+00:00
-- url     : https://prove2.me/submissions/e0898533-0d4a-4533-9584-27131f501447

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_ff.hex_f5.Thm_Kyprianou_Ch06_WorkerC2_markedClockProgressiveDeterministicJointLawV2
import Theorems.hex_70.hex_62.Thm_Kyprianou_Ch06_WorkerC2_markedClockRegenerationFromDeterministicJointLawV2
import Theorems.hex_bd.hex_9e.Thm_Kyprianou_Ch06_WorkerC2_markedClockAdmissibilityFromRegenerationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
open Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (hNae : ∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard)
    (hNloc : ∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (H : NNReal → Nat → MeasurableSpace OmegaExt)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hHmono : ∀ j, Monotone (fun t => H t j)) (hJmono : ∀ t, Monotone (H t))
    (hHle : ∀ t j, H t j ≤ mExt)
    (hHnull : ∀ t j (A : Set OmegaExt), Q A = 0 → @MeasurableSet OmegaExt (H t j) A)
    (hHN : ∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (fun z => Nmono t (pi z)))
    (hHM : ∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance (marks i))
    (hFin : ∀ᵐ omega ∂P, ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega}) :
    ∃ (Fext : NNReal → MeasurableSpace OmegaExt) (n : NNReal → Omega → Nat) (L : NNReal → OmegaExt → NNReal),
      IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
      (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (Fext t) B) ∧
      (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B → @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
      (∀ t, @Measurable Omega Nat (F t) inferInstance (n t)) ∧
      (∀ᵐ z ∂Q, ∀ t : NNReal, L t z = ∑ i ∈ Finset.range (n t (pi z) + 1), marks i z) ∧
      (∀ᵐ omega ∂P, ∀ t : NNReal, n t omega = ({s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega}).ncard) ∧
      (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (Fext t) {z | i ≤ n t (pi z) ∧ marks i z ∈ A}) ∧
      (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ n t (pi z) = j ∧ (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} = Q {z | z ∈ B ∧ n t (pi z) = j} * ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
      (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i)} = Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) ∧
      IsAdmissibleLocalTimeAtMaximum Q Fext (fun t z => X t (pi z)) L := by
  obtain ⟨Fext,hfil,hrc,hNull,hBase,hMark,hClock,hSuffix,hFuture,hJoint⟩ :=
    Kyprianou.Ch06.WorkerC2.markedClockProgressiveDeterministicJointLawV2
      P F X hX hF hComplete hAdapted hIndependentOfPast hirreg lam hl Nmono hNmeas hNmono hNae hNloc OmegaExt mExt Q pi marks hQprob hQcomp hpi_meas hpi_map hm_meas hExp hIID hMarkPath
  have hRegen := Kyprianou.Ch06.WorkerC2.markedClockRegenerationFromDeterministicJointLawV2
    P F X hX hF hComplete hAdapted hIndependentOfPast hirreg lam hl Nmono hNmeas hNmono hNae hNloc OmegaExt mExt Q pi marks hQprob hQcomp hpi_meas hpi_map hm_meas hExp hIID hMarkPath
    hFin Fext ⟨hfil,hrc⟩ hNull hBase hJoint
  have hAdm := Kyprianou.Ch06.WorkerC2.markedClockAdmissibilityFromRegenerationV2
    P F X hX hF hComplete hAdapted hIndependentOfPast hirreg lam hl Nmono hNmeas hNmono hNae hNloc OmegaExt mExt Q pi marks hQprob hQcomp hpi_meas hpi_map hm_meas hExp hIID hMarkPath
    hFin Fext ⟨hfil,hrc⟩ hClock hRegen
  refine ⟨Fext,Nmono,(fun (t : NNReal) (z : OmegaExt) => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z),hfil,hrc,hNull,hBase,hNmeas,?_,?_,hMark,hSuffix,hFuture,hAdm⟩
  · exact Filter.Eventually.of_forall fun _ _ => rfl
  · filter_upwards [hNae] with w hw t
    rw [hw t]
    congr 1
    ext u
    change ((X u w = runningMaximum X u w) ∧ (0 < u ∧ u ≤ t)) ↔
      (0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w)
    tauto
