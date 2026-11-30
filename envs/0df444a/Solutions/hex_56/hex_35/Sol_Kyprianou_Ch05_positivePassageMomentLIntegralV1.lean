-- Prove2me | solution 1 for Kyprianou.Ch05.positivePassageMomentLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:03:37.915407+00:00
-- url     : https://prove2.me/submissions/16cfa335-f764-4ec2-a6f8-59160ae7435a

import Theorems.hex_af.hex_23.Thm_Kyprianou_Ch05_markedPositivePassageNullMeasurableV1
import Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Positive passage exponential moment is the nonnegative integral against its mark law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ENNReal.ofReal (jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ∫⁻ p, ENNReal.ofReal (Real.exp (-beta*(x-p.2)-gamma*p.1))
        ∂(Measure.map (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) (P.restrict {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x})) := by
  classical
  let E : Set Omega := {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x}
  let Z := (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w))
  let f : Real × Real → Real := fun p => Real.exp (-beta*(x-p.2)-gamma*p.1)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hm0 := unkilledFinitePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx hfin
  have hm : AEMeasurable Z P := by
    apply ((by fun_prop : Measurable (fun p : Real × Real => (p.1*x,p.2*x))).comp_aemeasurable hm0).congr
    exact Eventually.of_forall fun w => by dsimp [Z]; simp only [div_mul_cancel₀ _ hx.ne']
  have hE : NullMeasurableSet E P := by
    simpa only [E,mem_Ioi,← and_assoc,and_self] using
      markedPositivePassageNullMeasurableV1 P Y Yleft death hKilled hLeft x hx
        (Ioi 0) (Icc 0 x) measurableSet_Ioi measurableSet_Icc Subset.rfl Subset.rfl
  have hbound := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  have he : jointFirstPassageMoment P Y Yleft death beta gamma x true =
      ∫ w in E, f (Z w) ∂P := by
    rw [← integral_indicator₀ hE]
    unfold jointFirstPassageMoment
    apply integral_congr_ae
    filter_upwards [hbound] with w hw
    by_cases h : PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w
    · have hu : passageUndershoot Y Yleft death x w ∈ Icc 0 x := by
        unfold passageUndershoot
        exact ⟨sub_nonneg.mpr (hw h.1).2.2.2,sub_le_self _ (hw h.1).2.2.1⟩
      rw [indicator_of_mem (show w ∈ E from ⟨h.1,h.2,hu⟩)]
      simp [h.1,h.2,f,Z,passageUndershoot]
    · rw [indicator_of_notMem (show w ∉ E from fun hw => h ⟨hw.1,hw.2.1⟩)]
      simp [h]
  have hi : Integrable (fun w => f (Z w)) (P.restrict E) := by
    apply Integrable.of_bound (hf.comp_aemeasurable hm.restrict).aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem₀ hE] with w hw
    have hn : 0 ≤ x - (Z w).2 := sub_nonneg.mpr hw.2.2.2
    have ho : 0 ≤ (Z w).1 := hw.2.1.le
    change ‖Real.exp (-beta*(x-(Z w).2)-gamma*(Z w).1)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hb hn,mul_nonneg hg ho])
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  symm
  exact lintegral_map' (hf.ennreal_ofReal.aemeasurable) hm.restrict
