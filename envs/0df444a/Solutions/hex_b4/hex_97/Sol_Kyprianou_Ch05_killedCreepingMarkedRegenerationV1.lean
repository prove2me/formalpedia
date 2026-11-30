-- Prove2me | solution 1 for Kyprianou.Ch05.killedCreepingMarkedRegenerationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:04:35.701581+00:00
-- url     : https://prove2.me/submissions/b9c5513e-9038-4bc4-9446-4758dcf516aa

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_55.hex_5b.Thm_Kyprianou_Ch05_creepingDiscountKernelV1
import Theorems.hex_e3.hex_34.Thm_Kyprianou_Ch05_unkilledClockFiniteInfiniteActivityV1
import Theorems.hex_01.hex_2c.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoInfiniteActivityV1
import Theorems.hex_a7.hex_aa.Thm_Kyprianou_Ch05_killedMarkedPassageOriginalDiscountV1
import Theorems.hex_74.hex_5d.Thm_Kyprianou_Ch05_upperCreepingLowerMarkDiscountV1
import Theorems.hex_6c.hex_22.Thm_Kyprianou_Ch05_discountedMarkedRestartIntegralV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Exact killed creeping above a marked lower passage regenerates through the residual spatial gap; the same finite underlying passage-time representative computes the lower marked mass. -/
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
    (r : ℝ) (hr : 0 < r) :
    ∃ s : Omega → NNReal,
      (∀ B : Set ℝ, MeasurableSet B →
        P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P) ∧
      (∀ x : ℝ, r ≤ x → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Iio x →
        P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
          PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
          ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P) := by
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  obtain ⟨K,hKm,hK,hKI⟩ := creepingDiscountKernelV1 P Y death eta hKilled T hTm hT E hEm hE
  have hfin := unkilledClockFiniteInfiniteActivityV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r hr T hT
  have hStrict := killedSubordinatorStrictMonoInfiniteActivityV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite
  refine ⟨fun w => (T (r,fun t => Y t w)).toNNReal,?_,?_⟩
  · intro B hB
    exact killedMarkedPassageOriginalDiscountV1 P Y death eta hKilled T hTm hT E hEm hE r hr B hB hfin
  · intro x hrx B hB hBx
    rw [upperCreepingLowerMarkDiscountV1 P Y death eta hKilled T hTm hT E hEm hE K hK r x hr hrx B hB]
    exact discountedMarkedRestartIntegralV1 P Y death eta hKilled hStrict T hTm hT E hE K hKm hK hKI
      r x hr hrx B hB hBx hfin
