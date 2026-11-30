-- Prove2me | solution 1 for Kyprianou.Ch05.exercise53SizeBiasedUniformRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:20.831515+00:00
-- url     : https://prove2.me/submissions/15fc429e-23ac-4e0e-81e3-493e65e14b9b

import Mathlib
import Theorems.hex_b9.hex_5f.Thm_Kyprianou_Ch05_finiteMeanPassageJointWeakLimit
import Theorems.hex_63.hex_4e.Thm_Kyprianou_Ch05_uniformSplitLawFromConvergenceV1
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_a1.hex_2b.Thm_Kyprianou_Ch05_subordinatorFiniteMeanJumpMomentV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Apply finite-mean joint convergence and the independent uniform split law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hNonLattice : NonLatticeMeasure (U 0))
    (V W Z Uunif : Omega → Real)
    (hMeasurableV : Measurable V)
    (hMeasurableW : Measurable W)
    (hMeasurableZ : Measurable Z)
    (hMeasurableU : Measurable Uunif)
    (hLimitPair : ∀ f : Real × Real → Real,
       IsBoundedContinuousTest f →
         Tendsto
           (fun x : Real => passageTestExpectation P Y Yleft death x f)
           atTop (nhds (∫ omega, f (V omega,W omega) ∂P)))
    (hLimitJump : ∀ g : Real → Real, Continuous g →
       (∃ M : Real, 0 ≤ M ∧ ∀ z : Real, |g z| ≤ M) →
         Tendsto
           (fun x : Real =>
             passageTestExpectation P Y Yleft death x
               (fun pair : Real × Real => g (pair.1+pair.2)))
           atTop (nhds (∫ omega, g (Z omega) ∂P)))
    (hUniform : Measure.map Uunif P =
       (volume : Measure Real).restrict (Set.Icc (0 : Real) 1))
    (hIndependent : ∀ (A : Set Real) (B : Set (Real × Real × Real)),
       MeasurableSet A → MeasurableSet B →
         P {omega : Omega |
           Uunif omega ∈ A ∧
           (V omega,W omega,Z omega) ∈ B} =
         P {omega : Omega | Uunif omega ∈ A} *
         P {omega : Omega | (V omega,W omega,Z omega) ∈ B}) :
  Measure.map (fun omega : Omega => (V omega,W omega)) P =
    Measure.map
      (fun omega : Omega =>
        ((1-Uunif omega)*Z omega,Uunif omega*Z omega)) P
 := by
  letI : SigmaFinite Pi := (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
  have hm := subordinatorFiniteMeanJumpMomentV1 P Y death d Pi Phi
    hKilled hTriplet hLaplaceLaw hMean
  have hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤ := by
    have hfin : ENNReal.ofReal d + (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) ≠ ⊤ := by
      rw [← hm]
      exact ENNReal.ofReal_ne_top
    exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mp hfin).2
  exact uniformSplitLawFromConvergenceV1 P V W Z Uunif hMeasurableV hMeasurableW
    hMeasurableZ hMeasurableU hUniform hIndependent Pi d _ hMoment
    (fun f x => passageTestExpectation P Y Yleft death x f)
    (finiteMeanPassageJointWeakLimit P Y Yleft death d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft U hPotential hMean hPositiveMean hNonLattice).1
    hLimitPair hLimitJump
