-- Prove2me | solution 1 for Kyprianou.Ch05.creepingZeroDriftEventualBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:40:02.572531+00:00
-- url     : https://prove2.me/submissions/e79e5e86-5de3-42f1-8c24-9c052921790a

import Theorems.hex_82.hex_24.Thm_Kyprianou_Ch05_exercise55CreepingZeroFiniteActivityV1
import Theorems.hex_33.hex_56.Thm_Kyprianou_Ch05_creepingEquivalenceDensity
import Theorems.hex_21.hex_a1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureV1
import Theorems.hex_53.hex_04.Thm_Kyprianou_Ch05_unkilledPassagePairAEMeasurablePositiveV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Split by jump activity and use zero-discount creeping. -/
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
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (hPotLim : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => ((U 0) (Set.Ioc x (x + y))).toReal)
        atTop (nhds (y / (∫ omega, Y 1 omega ∂P))))
    (hd : d = 0) :
  ∀ ε : Real, 0 < ε → ∀ᶠ x : Real in atTop, creepingProbability P Y death x ≤ ε := by
  classical
  intro e he
  filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
  suffices hz : creepingProbability P Y death x = 0 by rw [hz]; exact he.le
  by_cases hInfinite : Pi (Ioi (0 : Real)) = ⊤
  · have hL (t : NNReal) (theta : Real) (ht : 0 ≤ theta) :
        (∫ w, Real.exp (-theta * Y t w) ∂P) =
          Real.exp (-(t : Real) * (Phi theta - 0)) := by
        simpa using hLaplaceLaw t theta ht
    exact (creepingEquivalenceDensity P Y Yleft death 0 d Pi Phi hKilled hTriplet
      hL hLeft hInfinite U hPotential).1 hd x hx
  · have hzero := exercise55CreepingZeroFiniteActivityV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hPotential hLeft hInfinite hd 0 x le_rfl hx
    have hf := unkilledPassageAlmostSureV1 P Y death hKilled hFiniteMean hPositiveMean x
    have hm := unkilledPassagePairAEMeasurablePositiveV1 P Y Yleft death hKilled hLeft
      hFiniteMean hPositiveMean x hx
    let g : Omega → Real × Real := fun w =>
      (passageOvershoot Y death x w, passageUndershoot Y Yleft death x w)
    change AEMeasurable g P at hm
    let A : Set Omega := {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
    let B : Set Omega := {w | (hm.mk g w).1 = 0}
    have hB : MeasurableSet B :=
      (measurable_fst.comp hm.measurable_mk) (measurableSet_singleton 0)
    have hAB : A =ᵐ[P] B := by
      filter_upwards [hf,hm.ae_eq_mk] with w hw hg
      change (PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0) =
        ((hm.mk g w).1 = 0)
      have hge : passageOvershoot Y death x w = (hm.mk g w).1 := congrArg Prod.fst hg
      simp [hw,hge]
    have hI : exponentialCreepingMoment P Y death 0 x = (P B).toReal := by
      rw [← show (∫ w, B.indicator (fun _ : Omega => (1 : Real)) w ∂P) =
          (P B).toReal by simp [integral_indicator_const (1 : Real) hB, measureReal_def]]
      unfold exponentialCreepingMoment
      apply integral_congr_ae
      filter_upwards [hAB] with w hw
      change (w ∈ A) = (w ∈ B) at hw
      change (if w ∈ A then Real.exp _ else 0) = B.indicator (fun _ => 1) w
      simp [hw,Set.indicator_apply]
    change (P A).toReal = 0
    rw [measure_congr hAB,← hI,hzero]
