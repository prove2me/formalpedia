-- Prove2me | solution 1 for Kyprianou.Ch05.exercise56_jointLawScaleInvariance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:55:01.275277+00:00
-- url     : https://prove2.me/submissions/2370ca05-b3c2-450c-94ea-31688ebbe58a

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_f6.hex_f0.Thm_Kyprianou_Ch05_exercise56_stablePotentialDensity
import Theorems.hex_9f.hex_45.Thm_Kyprianou_Ch05_exercise56_stableLevyDensity
import Theorems.hex_7d.hex_bc.Thm_Kyprianou_Ch05_stablePassageAlmostSureV1
import Theorems.hex_f3.hex_06.Thm_Kyprianou_Ch05_stablePassageKernelDensityV1
import Theorems.hex_2b.hex_66.Thm_Kyprianou_Ch05_stableScaledPassageLawV1
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
open Kyprianou.Ch05

/-- Exercise 5.6, all four parts, in the stable regime 0<alpha<1. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
  ((∀ x : Real, 0 < x →
      ∀ (A B : Set Real), MeasurableSet A → MeasurableSet B →
        A ⊆ Set.Ioi 0 → B ⊆ Set.Ioc 0 x →
          positiveJointPassageLaw P Y Yleft death x A B =
            ∫⁻ u in A,
              (∫⁻ y in B,
                ENNReal.ofReal
                  ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
                    (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha))
                  ∂volume) ∂volume) ∧
     (∀ x : Real, 0 < x →
       P {omega : Omega | PassageFinite Y death x omega} = 1) ∧
     (∀ x y : Real, 0 < x → 0 < y →
       Measure.map
         (fun omega : Omega =>
           (passageOvershoot Y death x omega / x,
            passageUndershoot Y Yleft death x omega / x)) P =
       Measure.map
         (fun omega : Omega =>
           (passageOvershoot Y death y omega / y,
            passageUndershoot Y Yleft death y omega / y)) P))
 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx A B hA hB hAs hBs
    rw [killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
      (by simpa using hLaplaceLaw) hLeft U hPotential x hx A B hA hB hAs
      (hBs.trans (fun z hz => ⟨hz.1.le, hz.2⟩))]
    rw [exercise56_stablePotentialDensity P Y Yleft death d Pi Phi U alpha
      hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft,
      exercise56_stableLevyDensity P Y Yleft death d Pi Phi U alpha
      hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft]
    exact stablePassageKernelDensityV1 alpha x hAlpha.1 hAlpha.2 hx A B hA hB hAs hBs
  · exact stablePassageAlmostSureV1 P Y Yleft death d Pi Phi U alpha
      hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
  · exact stableScaledPassageLawV1 P Y Yleft death d Pi Phi U alpha
      hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
