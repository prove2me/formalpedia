-- Prove2me | solution 1 for Kyprianou.Ch05.finiteScaledPassageProbabilityFamilyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:01:50.445123+00:00
-- url     : https://prove2.me/submissions/ff24a24d-790f-4ad8-9318-0955bbc4c4c2

import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Scaled finite passage laws form a family of probability measures. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hPhi : 0 < Phi 1) :
    ∃ M : Real → ProbabilityMeasure (Real × Real),
      ∀ x : Real, 0 < x →
        ((M x : Measure (Real × Real)) = Measure.map
          (fun w : Omega => (passageOvershoot Y death x w / x,
            passageUndershoot Y Yleft death x w / x)) P) ∧
        (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
          (∫ z, f z ∂(M x : Measure (Real × Real))) =
            scaledPassageTestExpectation P Y Yleft death x f) := by
  classical
  let Z : Real → Omega → Real × Real := fun x w =>
    (passageOvershoot Y death x w / x,passageUndershoot Y Yleft death x w / x)
  have hfin (x : Real) := unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi
    hKilled hLaplaceLaw hPhi x
  have hm (x : Real) (hx : 0 < x) : AEMeasurable (Z x) P :=
    unkilledFinitePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx (hfin x)
  let M : Real → ProbabilityMeasure (Real × Real) := fun x => if hx : 0 < x then
    ⟨Measure.map (Z x) P,Measure.isProbabilityMeasure_map (hm x hx)⟩
    else ⟨Measure.dirac (0,0),Measure.dirac.isProbabilityMeasure⟩
  refine ⟨M,?_⟩
  intro x hx
  have hM : (M x : Measure (Real × Real)) = Measure.map (Z x) P := by
    simp [M,hx]
  refine ⟨hM,?_⟩
  intro f hf
  rw [hM,integral_map (hm x hx) hf.1.aestronglyMeasurable]
  unfold scaledPassageTestExpectation
  apply integral_congr_ae
  filter_upwards [hfin x] with w hw
  simp only [if_pos hw,Z]
