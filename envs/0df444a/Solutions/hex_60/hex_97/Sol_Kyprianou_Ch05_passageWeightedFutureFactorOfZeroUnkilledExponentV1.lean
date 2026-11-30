-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedFutureFactorOfZeroUnkilledExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:07:23.621055+00:00
-- url     : https://prove2.me/submissions/cf900d6c-7983-4c13-b914-208216002565

import Theorems.hex_e6.hex_a7.Thm_Kyprianou_Ch05_subordinator_zero_of_unitLaplace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (hzero : Phi 1 = eta) :
    ∀ s : NNReal,
      (∫ w : Omega, if PassageFinite Y death x w ∧
          ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
          - beta * Y (passageFiniteTime Y death x w + s) w)
      else 0 ∂P) =
      Real.exp (-(s : Real) * (alpha + Phi beta)) * exponentialFirstPassageMoment P Y death alpha beta x  := by
  have hpath := subordinator_zero_of_unitLaplace P Y hKilled.1.1 hKilled.1.2
    1 (by norm_num) (fun n => by rw [hLaplaceLaw _ 1 (by norm_num), hzero]; simp)
  have hnone : ∀ᵐ w ∂P, ¬ PassageFinite Y death x w := by
    filter_upwards [hpath] with w hw
    have he : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < death w ∧
        x < Y t w} = ∅ := by
      ext t
      simp [hw t,not_lt_of_ge hx]
    unfold PassageFinite strictUpcrossing
    rw [he, Set.image_empty, sInf_empty]
    simp
  intro s
  have hL : (∫ w : Omega, if PassageFinite Y death x w ∧
      ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : ℝ)
          - beta * Y (passageFiniteTime Y death x w + s) w) else 0 ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hnone] with w hw
    simp [hw]
  have hR : exponentialFirstPassageMoment P Y death alpha beta x = 0 := by
    unfold exponentialFirstPassageMoment
    apply integral_eq_zero_of_ae
    filter_upwards [hnone] with w hw
    simp [hw]
  rw [hL,hR,mul_zero]
