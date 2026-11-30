-- Prove2me | solution 1 for Kyprianou.Ch06.secondFactorisationStrictPassageAtExpClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:51:02.140584+00:00
-- url     : https://prove2.me/submissions/125171f4-1586-41d3-83ab-a312735d7038

import Theorems.hex_6a.hex_3a.Thm_Kyprianou_Ch06_randomPositiveTimeMaximumMeasurable
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_bf.hex_9e.Thm_Kyprianou_Ch06_strictPassageExpClockMarkovIdentity
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i}) :
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      AEMeasurable (fun omega => runningMaximum X (expTime alpha omega) omega) P ∧
      AEMeasurable (firstEntranceTime X 0 (Set.Ioi x)) P ∧
      0 < (∫ omega, Real.exp (-beta *
        runningMaximum X (expTime alpha omega) omega) ∂P)) ∧
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      (∫ omega,
        let tau := firstEntranceTime X 0 (Set.Ioi x) omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
          beta * X (tau.untopD 0) omega) ∂P) =
      (∫ omega,
        if x < runningMaximum X (expTime alpha omega) omega
        then Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega)
        else (0 : Real) ∂P) /
      (∫ omega,
        Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega) ∂P)) := by
  refine ⟨?_, strictPassageExpClockMarkovIdentity P X expTime hX hExpTimeMeas hExpTime hExpIndependent⟩
  intro alpha beta x ha hb
  have hp : ∀ᵐ w ∂P, 0 < expTime alpha w := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hExpTimeMeas alpha ha))).mpr
    simpa using hExpTime alpha ha 0
  obtain ⟨hm,hd⟩ := randomPositiveTimeMaximumMeasurable P X hX (expTime alpha) (hExpTimeMeas alpha ha) hp
  exact ⟨hm, strictUpperEntranceAEMeasurable P X hX x, hd beta hb⟩
