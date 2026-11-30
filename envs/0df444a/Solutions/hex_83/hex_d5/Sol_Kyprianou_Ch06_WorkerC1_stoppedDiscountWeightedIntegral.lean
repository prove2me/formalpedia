-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.stoppedDiscountWeightedIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:10:15.021073+00:00
-- url     : https://prove2.me/submissions/161b8d0f-a020-46ec-9cbf-3c55e6518a80

import Theorems.hex_15.hex_d1.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedWeightedIntegral
import Mathlib
import Theorems.hex_ce.hex_d3.Thm_Kyprianou_Ch06_WorkerC1_generalStoppedMarkedProduct
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (E : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] E →
      P {w | w ∈ E ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P E * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (t : Omega → NNReal) (ht : ∀ w, tau w ≠ ⊤ → tau w = (t w : WithTop NNReal))
    (A : Set Omega) (hA : ∀ s : NNReal, MeasurableSet[F s]
      (A ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (hAm : MeasurableSet A)
    (f : WithTop NNReal → Real) (g : (NNReal → Real) → Real)
    (hf : Measurable f) (hg : Measurable g) (hfTop : f ⊤ = 0) :
    let Y := fun w u => X (t w + u) w - X (t w) w
    (∫ w in A, f (tau w) * g (Y w) ∂P) =
      (∫ w in A, f (tau w) ∂P) * (∫ w, g (fun u => X u w) ∂P) := by
  let S : Set Omega := {w | tau w ≠ ⊤}
  let D := A ∩ S
  let Y := fun w u => X (t w + u) w - X (t w) w
  have hτm : Measurable tau := hTau.measurable.mono hTau.measurableSpace_le le_rfl
  have hSm : MeasurableSet S := (measurableSet_eq_fun hτm measurable_const).compl
  have hI (C : Set (WithTop NNReal)) (hC : MeasurableSet C) (s : NNReal) :
      MeasurableSet[F s] (tau ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by
    exact (hTau.measurable hC).2 s
  have h := WorkerC1.generalStoppedWeightedIntegral P F X hX hIndependent tau hTau t ht A hA
    tau hτm hI f g hf hg
  change (∫ w in D, f (tau w) * g (Y w) ∂P) =
      (∫ w in D, f (tau w) ∂P) * (∫ w, g (fun u => X u w) ∂P) at h
  change (∫ w in A, f (tau w) * g (Y w) ∂P) =
      (∫ w in A, f (tau w) ∂P) * (∫ w, g (fun u => X u w) ∂P)
  have hInt (v : Omega → Real) (hv : ∀ w, tau w = ⊤ → v w = 0) :
      (∫ w in A, v w ∂P) = ∫ w in D, v w ∂P := by
    rw [← integral_indicator hAm,← integral_indicator (hAm.inter hSm)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hwa : w ∈ A
    · by_cases hwt : tau w = ⊤
      · have hwd : w ∉ D := fun hw => hw.2 hwt
        change A.indicator v w = D.indicator v w
        rw [Set.indicator_of_mem hwa,Set.indicator_of_notMem hwd,hv w hwt]
      · have hwd : w ∈ D := ⟨hwa,hwt⟩
        rw [Set.indicator_of_mem hwa,Set.indicator_of_mem hwd]
    · have hwd : w ∉ D := fun hw => hwa hw.1
      rw [Set.indicator_of_notMem hwa,Set.indicator_of_notMem hwd]
  rw [hInt (fun w => f (tau w)*g (Y w)) (fun w hw => by rw [hw,hfTop,zero_mul]),
    hInt (fun w => f (tau w)) (fun w hw => by rw [hw,hfTop])]
  exact h
