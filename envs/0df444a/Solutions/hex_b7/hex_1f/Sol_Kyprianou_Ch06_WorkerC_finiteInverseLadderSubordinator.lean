-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.finiteInverseLadderSubordinator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:34:29.041528+00:00
-- url     : https://prove2.me/submissions/a6de25ce-2b4a-475c-93e8-bbfb6bef9117

import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_53.hex_97.Thm_Kyprianou_Ch06_WorkerC_finiteLadderStartsAtZero
import Theorems.hex_13.hex_7c.Thm_Kyprianou_Ch06_WorkerC_finiteLadderJointIncrements
import Theorems.hex_dc.hex_88.Thm_Kyprianou_Ch06_WorkerC_finiteLadderCadlag
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    (∀ᵐ omega ∂P, ∀ t : NNReal, inverseLocalTime L t omega ≠ ⊤) →
      IsBivariateSubordinator P ladder := by
  dsimp only
  intro hf
  obtain ⟨hm, hmono⟩ := Kyprianou.Ch06.WorkerC.finiteLadderMeasurableMonotone P F X L hX hLocal hComplete hAdapted hIndependentOfPast hf
  have hz := Kyprianou.Ch06.WorkerC.finiteLadderStartsAtZero P F X L hX hLocal hComplete hAdapted hIndependentOfPast hf
  obtain ⟨hs, hi⟩ := Kyprianou.Ch06.WorkerC.finiteLadderJointIncrements P F X L hX hLocal hComplete hAdapted hIndependentOfPast hf
  have hc := Kyprianou.Ch06.WorkerC.finiteLadderCadlag P F X L hX hLocal hComplete hAdapted hIndependentOfPast hf
  exact ⟨hm, hz, hmono, hs, hi, hc⟩
