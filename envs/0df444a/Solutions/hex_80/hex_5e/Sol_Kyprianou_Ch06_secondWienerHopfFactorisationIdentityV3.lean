-- Prove2me | solution 1 for Kyprianou.Ch06.secondWienerHopfFactorisationIdentityV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:36:58.321371+00:00
-- url     : https://prove2.me/submissions/45ceeefc-888d-4907-9738-d17ec9ed5ba1

import Theorems.hex_be.hex_84.Thm_Kyprianou_Ch06_secondFactorisationStrictPassageAtExpClock
import Theorems.hex_9b.hex_db.Thm_Kyprianou_Ch06_secondFactorisationIntegratedOvershoot
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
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
          runningMaximum X (expTime alpha omega) omega) ∂P)) ∧
    (¬ IsSubordinatorProcess P X →
      ∀ (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
        (kappa : Real → Real → Real),
        IsAdmissibleLocalTimeAtMaximum P F X L →
        (∀ (alpha beta : Real), 0 ≤ alpha → 0 ≤ beta →
      ∀ t : NNReal,
        (∫ omega,
          let tau := inverseLocalTime L t omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
            beta * runningMaximum X (tau.untopD 0) omega) ∂P) =
        Real.exp (-(t : Real) * kappa alpha beta)) →
      (∀ (alpha beta q : Real),
      0 < alpha → 0 ≤ beta → 0 < q →
      kappa alpha q ≠ 0 ∧
      (q = beta →
        DifferentiableAt Real (fun u => kappa alpha u) beta) ∧
      (∫ x in Set.Ioi (0 : Real),
        Real.exp (-q * x) *
          (∫ omega,
            let tau := firstEntranceTime X 0 (Set.Ioi x) omega
            if tau = ⊤ then (0 : Real)
            else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
              beta * (X (tau.untopD 0) omega - x)) ∂P) ∂volume) =
      (if q = beta then
        deriv (fun u => kappa alpha u) beta /
          kappa alpha beta
      else
        (kappa alpha q - kappa alpha beta) /
          ((q - beta) * kappa alpha q)))) := by
  have h := secondFactorisationStrictPassageAtExpClock P X expTime hX hExpTimeMeas hExpTime hExpIndependent
  exact ⟨h.1,h.2,secondFactorisationIntegratedOvershoot P X expTime hX hExpTimeMeas hExpTime hExpIndependent h⟩
