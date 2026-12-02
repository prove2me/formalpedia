-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.combinedMonotoneCountBaseFieldsMarksForMarkedExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T04:07:04.675412+00:00
-- url     : https://prove2.me/submissions/539a6318-690f-486b-82a0-40fd4c81c675

-- Combined Nmono + Hmarks for f9e split: 38a8 count + 556b base fields + marks.
-- Imports Proved 38a8 + 556b genuinely toward f7d (connects 556b UNVERIFIED).
-- Split: 40 lines, >5, <250, not thousands. Parent f9e will import this child.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_38.hex_a8.Thm_Kyprianou_Ch06_WorkerC2_monotoneCountForMaximumContacts
import Theorems.hex_55.hex_6b.Thm_Kyprianou_Ch06_WorkerC2_stratifiedBaseFieldsWithMarksForMarkedExtension
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hFin' : ∀ᵐ w ∂P, ∀ t : NNReal,
      ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).Finite)
    (lam : Real) (hl : 0 < lam) :
    ∃ (Nmono : NNReal → Omega → Nat) (OmegaExt : Type)
      (mExt : MeasurableSpace OmegaExt),
      letI : MeasurableSpace OmegaExt := mExt
      ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
        (marks : Nat → OmegaExt → NNReal)
        (H : NNReal → Nat → MeasurableSpace OmegaExt),
        (∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t)) ∧
        (∀ w, Monotone (fun t => Nmono t w)) ∧
        (∀ᵐ w ∂P, ∀ t : NNReal,
          Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard) ∧
        (∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w) ∧
        IsProbabilityMeasure Q ∧ Q.IsComplete ∧ Measurable pi ∧
        Measure.map pi Q = P ∧
        (∀ i, Measurable (marks i)) ∧
        (∀ (i : Nat) (t : NNReal),
          Q {z | t < marks i z} =
            ENNReal.ofReal (Real.exp (-lam * (t : Real)))) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal),
          (∀ i, MeasurableSet (A i)) →
          Q {z | ∀ i : Fin k, marks i z ∈ A i} =
            ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
        (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
          (∀ i, MeasurableSet (A i)) → MeasurableSet B →
          Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
            P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧
        (∀ j, Monotone (fun t => H t j)) ∧
        (∀ t, Monotone (H t)) ∧
        (∀ t j, H t j ≤ mExt) ∧
        (∀ t j (A : Set OmegaExt),
          Q A = 0 → @MeasurableSet OmegaExt (H t j) A) ∧
        (∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance
          (fun z => Nmono t (pi z))) ∧
        (∀ t j i, i ≤ j → @Measurable OmegaExt NNReal (H t j) inferInstance
          (marks i)) := by
  obtain ⟨Nmono, hNmeas, hNmono, hNae, hNloc⟩ :=
    Kyprianou.Ch06.WorkerC2.monotoneCountForMaximumContacts
      P F X hX hF hComplete hAdapted hFin'
  obtain ⟨OmegaExt, mExt, Q, pi, marks, H, hQprob, hQcomp, hpi_meas, hpi_map,
    hm_meas, hExp, hIID, hMarkPath, hHmono, hJmono, hHle, hHnull, hHN, hHM⟩ :=
    Kyprianou.Ch06.WorkerC2.stratifiedBaseFieldsWithMarksForMarkedExtension
      P F hF lam hl Nmono hNmeas
  exact ⟨Nmono, OmegaExt, mExt, Q, pi, marks, H,
    hNmeas, hNmono, hNae, hNloc,
    hQprob, hQcomp, hpi_meas, hpi_map, hm_meas, hExp, hIID, hMarkPath,
    hHmono, hJmono, hHle, hHnull, hHN, hHM⟩
