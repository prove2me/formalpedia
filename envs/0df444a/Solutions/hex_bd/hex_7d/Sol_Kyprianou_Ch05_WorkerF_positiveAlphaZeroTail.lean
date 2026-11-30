-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveAlphaZeroTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:02:10.844169+00:00
-- url     : https://prove2.me/submissions/a0051d32-0523-4970-b204-04aeb1b355f5

import Theorems.hex_71.hex_5f.Thm_Kyprianou_Ch05_exercise58_crossingProbability
import Theorems.hex_46.hex_c6.Thm_Kyprianou_Ch05_WorkerF_killedOvershootAE
import Theorems.hex_b3.hex_cf.Thm_Kyprianou_Ch05_WorkerF_killedOvershootNonnegative
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_WorkerF_conditionalAtomTailComplement
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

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
    ∀ G : Measure Real, IsProbabilityMeasure G →
      G (Set.Iio (0 : Real)) = 0 →
      G {0} = ENNReal.ofReal (d*alpha/eta) →
      (Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta))) →
      Tendsto
        (fun x : Real =>
          (P {omega : Omega |
            PassageFinite Y death x omega ∧
            0 < passageOvershoot Y death x omega}).toReal /
            (P {omega : Omega | PassageFinite Y death x omega}).toReal)
        atTop (nhds ((G (Set.Ioi (0 : Real))).toReal)))
 := by
  intro ha G hG hSupport hAtom hCreep
  letI := hG
  have hGn : ∀ᵐ z ∂G, z ∈ (Set.univ : Set ℝ) → 0 ≤ id z := by
    rw [ae_iff]
    simpa [Set.Iio, not_le] using hSupport
  have hpG : 0 < (G (Set.univ : Set ℝ)).toReal := by simp
  have hGt := WorkerF.conditionalAtomTailComplement G Set.univ id
    MeasurableSet.univ.nullMeasurableSet measurable_id.aemeasurable hGn hpG
  simp only [Set.mem_univ, true_and, id_eq, measure_univ, ENNReal.toReal_one,
    div_one] at hGt
  change (G (Set.Ioi (0 : ℝ))).toReal = 1 - (G {0}).toReal at hGt
  rw [hAtom, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg hTriplet.2.1 ha.le) hEta.le)] at hGt
  rw [hGt]
  have hL := hCreep.const_sub 1
  apply hL.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  obtain ⟨hE,hF⟩ := WorkerF.killedOvershootAE P Y death eta x hKilled hx
  have hN := WorkerF.killedOvershootNonnegative P Y death eta x hKilled hx
  have hp : 0 < (P {w | PassageFinite Y death x w}).toReal := by
    rw [exercise58_crossingProbability P Y death eta d alpha Pi Phi U hEta hKilled
      hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi x hx]
    exact mul_pos hEta (hClassL.2.2.2.2.1 x hx)
  exact (WorkerF.conditionalAtomTailComplement P
    {w | PassageFinite Y death x w} (passageOvershoot Y death x) hE hF hN hp).symm
