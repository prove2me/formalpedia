-- Prove2me | solution 1 for Kyprianou.Ch05.exercise58_positiveAlphaLimitLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:26:36.336823+00:00
-- url     : https://prove2.me/submissions/4ecd4fc1-9465-416c-b1b0-06885102e49a

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
import Theorems.hex_7f.hex_73.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaCandidateLaw
import Theorems.hex_8d.hex_a2.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaCreepingLimit
import Theorems.hex_bd.hex_7d.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaZeroTail
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

/-- Combine the candidate law, creeping limit and zero threshold extension. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (0 < alpha →
     ∃ G : Measure Real, IsProbabilityMeasure G ∧
       G (Set.Iio (0 : Real)) = 0 ∧
       G {0} = ENNReal.ofReal (d*alpha/eta) ∧
       (∀ u : Real, 0 ≤ u →
         (G (Set.Ioi u)).toReal =
           limitingKilledOvershootTail eta alpha Phi Pi u) ∧
       (∀ beta : Real, 0 ≤ beta →
         ∫ z in Set.Ioi (0 : Real),
           Real.exp (-beta*z) ∂G =
           (alpha*Phi beta / (eta*(alpha+beta))) -
              d*alpha/eta) ∧
       (∀ u : Real, 0 ≤ u →
         Tendsto
           (fun x : Real =>
             (P {omega : Omega |
               PassageFinite Y death x omega ∧
               u < passageOvershoot Y death x omega}).toReal /
                 (P {omega : Omega |
                   PassageFinite Y death x omega}).toReal)
           atTop (nhds ((G (Set.Ioi u)).toReal))) ∧
       Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta)))
 := by
  intro ha
  obtain ⟨G,hG,hSupport,hAtom,hTail,hLaplace,hPositive⟩ :=
    WorkerF.positiveAlphaCandidateLaw P Y death eta d alpha Pi Phi U
      hEta hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi ha
  have hCreep := WorkerF.positiveAlphaCreepingLimit P Y death eta d alpha Pi Phi U
    hEta hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi ha
  refine ⟨G,hG,hSupport,hAtom,hTail,hLaplace,?_,hCreep⟩
  intro u hu
  rcases lt_or_eq_of_le hu with hu' | hu'
  · exact hPositive u hu'
  · subst u
    exact WorkerF.positiveAlphaZeroTail P Y death eta d alpha Pi Phi U
      hEta hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi
      ha G hG hSupport hAtom hCreep
