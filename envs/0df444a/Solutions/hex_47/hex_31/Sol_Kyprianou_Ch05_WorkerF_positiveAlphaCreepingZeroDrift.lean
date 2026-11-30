-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveAlphaCreepingZeroDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:20.067054+00:00
-- url     : https://prove2.me/submissions/a87cd2ae-3d33-4bd2-ae3e-15a14495d472

import Theorems.hex_7f.hex_73.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaCandidateLaw
import Theorems.hex_84.hex_89.Thm_Kyprianou_Ch05_WorkerF_zeroAtomFromPositiveTailConvergence
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_WorkerF_conditionalAtomTailComplement
import Theorems.hex_46.hex_c6.Thm_Kyprianou_Ch05_WorkerF_killedOvershootAE
import Theorems.hex_b3.hex_cf.Thm_Kyprianou_Ch05_WorkerF_killedOvershootNonnegative
import Theorems.hex_71.hex_5f.Thm_Kyprianou_Ch05_exercise58_crossingProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
open Set
open scoped Topology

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
  (d = 0 → 0 < alpha →
       Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta)))
 := by
  intro hd ha
  obtain ⟨G,hG,hGs,hGa,hGt,hGl,hGc⟩ := WorkerF.positiveAlphaCandidateLaw P Y death
    eta d alpha Pi Phi U hEta hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi ha
  letI := hG
  have hGa0 : G {0} = 0 := by simpa [hd] using hGa
  have hset : Iic (0 : ℝ) = Iio 0 ∪ ({0} : Set ℝ) := by
    ext z
    simp only [mem_Iic,mem_union,mem_Iio,mem_singleton_iff]
    exact le_iff_lt_or_eq
  have hG0 : G (Iic (0 : ℝ)) = 0 := by rw [hset]; exact measure_union_null hGs hGa0
  rw [hd,zero_mul,zero_div]
  apply WorkerF.zeroAtomFromPositiveTailConvergence G _
    (fun u x => (P {w | PassageFinite Y death x w ∧ u < passageOvershoot Y death x w}).toReal /
      (P {w | PassageFinite Y death x w}).toReal) hG0
  · exact Eventually.of_forall fun x => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · intro u hu
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    obtain ⟨hE,hF⟩ := WorkerF.killedOvershootAE P Y death eta x hKilled hx
    have hN := WorkerF.killedOvershootNonnegative P Y death eta x hKilled hx
    have hp : 0 < (P {w | PassageFinite Y death x w}).toReal := by
      rw [exercise58_crossingProbability P Y death eta d alpha Pi Phi U hEta hKilled
        hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi x hx]
      exact mul_pos hEta (hClassL.2.2.2.2.1 x hx)
    have hc := WorkerF.conditionalAtomTailComplement P {w | PassageFinite Y death x w}
      (passageOvershoot Y death x) hE hF hN hp
    have hsub : {w | PassageFinite Y death x w ∧ u < passageOvershoot Y death x w} ⊆
        {w | PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w} :=
      fun w hw => ⟨hw.1,hu.trans hw.2⟩
    have hh := div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)) hp.le
    simp only [Set.mem_setOf_eq] at hc
    linarith
  · exact hGc
