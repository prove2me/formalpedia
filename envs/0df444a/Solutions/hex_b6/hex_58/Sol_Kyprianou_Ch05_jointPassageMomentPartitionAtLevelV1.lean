-- Prove2me | solution 1 for Kyprianou.Ch05.jointPassageMomentPartitionAtLevelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:56:52.18717+00:00
-- url     : https://prove2.me/submissions/3cebf859-f135-4c99-b4cd-9caec60df8f9

import Theorems.hex_e3.hex_59.Thm_Kyprianou_Ch05_unkilledFinitePassageUnscaledPairAEV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The full marked passage moment splits into positive overshoot and zero-overshoot contributions. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w)
    (hmark : ∀ᵐ w ∂P, passageOvershoot Y death x w = 0 →
      beta * Yleft (passageFiniteTime Y death x w) w = beta*x) :
    jointFirstPassageMoment P Y Yleft death beta gamma x false =
      jointFirstPassageMoment P Y Yleft death beta gamma x true +
        Real.exp (-beta*x)*creepingProbability P Y death x := by
  classical
  let O := passageOvershoot Y death x
  let V := fun w => Yleft (passageFiniteTime Y death x w) w
  let f : Omega → Real := fun w => Real.exp (-beta*V w-gamma*O w)
  let A : Set Omega := {w | 0 < O w}
  let C : Set Omega := {w | O w = 0}
  have hm := unkilledFinitePassageUnscaledPairAEV1 P Y Yleft death hKilled hLeft x hx hfin
  have hO : AEMeasurable O P := hm.fst
  have hV : AEMeasurable V P := by
    apply (aemeasurable_const.sub hm.snd).congr
    exact Eventually.of_forall fun w => by dsimp [V,passageUndershoot]; ring
  have hA : NullMeasurableSet A P := by
    change NullMeasurableSet (O ⁻¹' Ioi 0) P
    exact hO.nullMeasurable (measurableSet_Ioi : MeasurableSet (Ioi (0 : Real)))
  have hC : NullMeasurableSet C P := hO.nullMeasurable (measurableSet_singleton 0)
  have hf : AEMeasurable f P := by dsimp [f]; fun_prop
  have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  have hAE : ∀ᵐ w ∂P, 0 ≤ O w ∧ 0 ≤ V w ∧ f w ≤ 1 := by
    filter_upwards [hfin,hB] with w hw hbw
    have h1 : 0 ≤ O w := sub_nonneg.mpr (hbw hw).2.1
    have h2 : 0 ≤ V w := (hbw hw).2.2.1
    exact ⟨h1,h2,Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg hb h2,mul_nonneg hg h1])⟩
  have hi : Integrable (A.indicator f) P := by
    apply Integrable.of_bound (hf.indicator₀ hA).aestronglyMeasurable 1
    filter_upwards [hAE] with w hw
    by_cases h : w ∈ A
    · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact hw.2.2
    · simp [indicator_of_notMem h]
  have hj : Integrable (C.indicator (fun _ : Omega => Real.exp (-beta*x))) P :=
    (integrable_const _).indicator₀ hC
  have hJ : jointFirstPassageMoment P Y Yleft death beta gamma x true =
      ∫ w, A.indicator f w ∂P := by
    unfold jointFirstPassageMoment
    apply integral_congr_ae
    filter_upwards [hfin] with w hw
    by_cases h : 0 < passageOvershoot Y death x w
    · rw [indicator_of_mem (show w ∈ A from h)]
      simp [hw,f,V,O,h]
    · rw [indicator_of_notMem (show w ∉ A from h)]
      simp [hw,h]
  have hR : creepingProbability P Y death x = (P C).toReal := by
    unfold creepingProbability
    congr 1
    apply measure_congr
    filter_upwards [hfin] with w hw
    apply propext
    change (PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0) ↔ O w = 0
    simp [O,hw]
  have hCint : (∫ w, C.indicator (fun _ : Omega => Real.exp (-beta*x)) w ∂P) =
      Real.exp (-beta*x)*(P C).toReal := by
    rw [integral_indicator₀ hC,setIntegral_const,smul_eq_mul,Measure.real,mul_comm]
  rw [hJ,hR,← hCint,← integral_add hi hj]
  unfold jointFirstPassageMoment
  apply integral_congr_ae
  filter_upwards [hfin,hAE,hmark] with w hw hbw hm
  have hz : O w = 0 ∨ 0 < O w := hbw.1.eq_or_lt.imp Eq.symm id
  rcases hz with hz | hp
  · simp [hw,A,C,O,V,f,hz,hm hz]
  · simp [hw,A,C,O,V,f,hp,hp.ne']
