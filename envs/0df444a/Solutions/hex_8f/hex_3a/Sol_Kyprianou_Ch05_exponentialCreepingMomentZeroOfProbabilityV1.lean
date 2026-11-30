-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialCreepingMomentZeroOfProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:39:44.119928+00:00
-- url     : https://prove2.me/submissions/b824dbc2-612f-4164-987c-b8b6c07614b4

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (alpha x : ℝ) (h : creepingProbability P Y death x = 0) :
    exponentialCreepingMoment P Y death alpha x = 0 := by
  classical
  let A : Set Omega := {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
  have hm : (P A).toReal = 0 := h
  have hnull : P A = 0 := by
    have he := ENNReal.ofReal_toReal (measure_ne_top P A)
    rw [hm, ENNReal.ofReal_zero] at he
    exact he.symm
  unfold exponentialCreepingMoment
  apply integral_eq_zero_of_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with w hw
  exact if_neg hw
