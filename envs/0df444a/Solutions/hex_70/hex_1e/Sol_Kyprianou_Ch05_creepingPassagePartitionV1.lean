-- Prove2me | solution 1 for Kyprianou.Ch05.creepingPassagePartitionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:07:31.737451+00:00
-- url     : https://prove2.me/submissions/59122423-8bb5-407f-a9d9-1ba614c470b0

import Theorems.hex_09.hex_6c.Thm_Kyprianou_Ch05_killedPassageBoundaryAEV1
import Theorems.hex_a0.hex_0a.Thm_Kyprianou_Ch05_killedMarkedEventNullMeasurableV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Partition finite passage by exact landing and positive overshoot, using measurable subsets of the null-measurable events. -/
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
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal (creepingProbability P Y death x) +
      jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x) =
        P {w | PassageFinite Y death x w} := by
  classical
  let C : Set Omega := {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
  let J : Set Omega := {w | PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w}
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hC : NullMeasurableSet C P := by
    simpa [C,passageOvershoot,sub_eq_zero] using
      killedMarkedEventNullMeasurableV1 P Y death eta hKilled T hTm hT E hEm hE
        x hx {x} (measurableSet_singleton x)
  have hJ : NullMeasurableSet J P := by
    simpa [J,passageOvershoot,sub_pos] using
      killedMarkedEventNullMeasurableV1 P Y death eta hKilled T hTm hT E hEm hE
        x hx (Ioi x) measurableSet_Ioi
  obtain ⟨A,hAC,hAm,hA⟩ := hC.exists_measurable_subset_ae_eq
  obtain ⟨B,hBJ,hBm,hB⟩ := hJ.exists_measurable_subset_ae_eq
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro w ha hb
    exact (ne_of_gt (hBJ hb).2) (hAC ha).2
  have hb := killedPassageBoundaryAEV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft x hx
  have hUnion : (A ∪ B : Set Omega) =ᵐ[P] {w | PassageFinite Y death x w} := by
    filter_upwards [hA,hB,hb] with w ha hb hc
    change (A w ∨ B w) = PassageFinite Y death x w
    rw [ha,hb]
    apply propext
    change (_ ∧ _ = 0) ∨ (_ ∧ 0 < _) ↔ _
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      rcases eq_or_lt_of_le (hc h).1 with he|he
      · exact Or.inl ⟨h,he.symm⟩
      · exact Or.inr ⟨h,he⟩
  have hJe : J =ᵐ[P] {w | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧ passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x} := by
    filter_upwards [hb] with w hw
    apply propext
    change (_ ∧ _) ↔ _
    exact ⟨fun h => ⟨h.1,h.2,h.2,(hw h.1).2⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have hkernel := killedJointPassageKernel P Y Yleft death eta d Pi Phi hKilled hTriplet
    hLaplaceLaw hLeft U hPotential x hx (Ioi 0) (Icc 0 x)
    measurableSet_Ioi measurableSet_Icc Subset.rfl Subset.rfl
  have hJmass : P J = jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x) :=
    (measure_congr hJe).trans hkernel
  change ENNReal.ofReal (P C).toReal + _ = _
  rw [ENNReal.ofReal_toReal (measure_ne_top P C),← hJmass,
    ← measure_congr hA,← measure_congr hB,← measure_union hdis hBm]
  exact measure_congr hUnion
