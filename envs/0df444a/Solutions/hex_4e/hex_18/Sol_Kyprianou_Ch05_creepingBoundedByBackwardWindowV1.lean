-- Prove2me | solution 1 for Kyprianou.Ch05.creepingBoundedByBackwardWindowV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:13:49.358043+00:00
-- url     : https://prove2.me/submissions/8b555cc5-8afc-40c5-8c2b-1a9daf0b7bb8

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Every exact creeping path at a level within a backward window visits that window before death. This yields the probability bound by almost-sure inclusion. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (r y x : ℝ) (hr : 0 < r) (hry : r ≤ y) (hyx : y < x) :
    creepingProbability P Y death y ≤
      (P {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}).toReal := by
  obtain ⟨T,_,hT⟩ := jointMonotonePassageClockBorelV1
  have hsub : ∀ᵐ w ∂P, w ∈ {w | PassageFinite Y death y w ∧ passageOvershoot Y death y w = 0} →
      w ∈ {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x} := by
    filter_upwards [hKilled.1.2] with w hm hw
    let f : NNReal → ℝ := fun t => Y t w
    have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
    have hclock := strictKilledClockFromUnkilledV1 Y death y w (T (y,f))
      (hT y f (hr.trans_le hry) hm hz)
    have hd : T (y,f) < (death w : ENNReal) := by
      by_contra hh
      rw [if_neg hh] at hclock
      exact hw.1 hclock
    rw [if_pos hd] at hclock
    have ht : passageFiniteTime Y death y w = (T (y,f)).toNNReal := congrArg ENNReal.toNNReal hclock
    have hpost : Y (T (y,f)).toNNReal w = y := by
      have he := hw.2
      unfold passageOvershoot at he
      rw [ht] at he
      exact sub_eq_zero.mp he
    refine ⟨(T (y,f)).toNNReal,?_,?_,?_⟩
    · change ((T (y,f)).toNNReal : ENNReal) < (death w : ENNReal)
      simpa only [ENNReal.coe_toNNReal (ne_of_lt (hd.trans_le le_top))] using hd
    · rwa [hpost]
    · rwa [hpost]
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
