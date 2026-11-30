-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassageTestCentrePositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:14.833765+00:00
-- url     : https://prove2.me/submissions/5224e096-dec2-4302-9bde-bb1d0b945f8e

import Theorems.hex_53.hex_04.Thm_Kyprianou_Ch05_unkilledPassagePairAEMeasurablePositiveV1
import Theorems.hex_21.hex_a1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Centre a bounded continuous passage test at a positive barrier. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (x : Real) (hx : 0 < x)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) (c : Real) :
    passageTestExpectation P Y Yleft death x (fun p => f p-c) =
      passageTestExpectation P Y Yleft death x f - c := by
  classical
  let G : Omega → Real × Real := fun w =>
    (passageOvershoot Y death x w,passageUndershoot Y Yleft death x w)
  have hG : AEMeasurable G P :=
    unkilledPassagePairAEMeasurablePositiveV1 P Y Yleft death hKilled hLeft
      hFiniteMean hPositiveMean x hx
  have hfin := unkilledPassageAlmostSureV1 P Y death hKilled hFiniteMean hPositiveMean x
  have he (g : Real × Real → Real) : passageTestExpectation P Y Yleft death x g =
      ∫ w, g (G w) ∂P := by
    unfold passageTestExpectation
    apply integral_congr_ae
    filter_upwards [hfin] with w hw
    simp [hw,G]
  rw [he,he]
  obtain ⟨M,hM,hb⟩ := hf.2
  have hi : Integrable (fun w => f (G w)) P :=
    (integrable_const M).mono' (hf.1.measurable.comp_aemeasurable hG).aestronglyMeasurable
      (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hb (G w))
  rw [integral_sub hi (integrable_const c)]
  simp
