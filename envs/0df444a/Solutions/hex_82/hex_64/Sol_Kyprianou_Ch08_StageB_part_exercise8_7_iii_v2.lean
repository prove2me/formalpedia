-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_7_iii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:21.172999+00:00
-- url     : https://prove2.me/submissions/73040e47-494c-4d61-85c6-8fa434e1b8d2

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_f4.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageLIntegralActual
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_15.hex_90.Thm_Kyprianou_Ch08_StageB_noPointContactBeforeStrictNegativeCrossing
import Theorems.hex_2d.hex_1b.Thm_Kyprianou_Ch08_StageB_completed_real_levy_sections
import Theorems.hex_4b.hex_a3.Thm_Kyprianou_Ch08_StageB_completion_real_integral_agreement
import Theorems.hex_b9.hex_c4.Thm_Kyprianou_Ch08_StageB_actual_negative_point_two_discount_means_complete
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

private theorem discountMeasPoint87 (p : ℝ) : Measurable (discountedAt p) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.measurable_exp.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt p = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

private theorem clockZeroPoint87 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Ω → WithTop ℝ≥0) (ht : Measurable T)
    (hE : (∫ w, discountedAt 1 (T w) ∂P) = 1) : ∀ᵐ w ∂P, T w = 0 := by
  have hb (z : WithTop ℝ≥0) : 0 ≤ discountedAt 1 z ∧ discountedAt 1 z ≤ 1 := by
    cases z with
    | top => simp [discountedAt]
    | coe t =>
      change 0 ≤ Real.exp (-(1 : ℝ) * (t : ℝ)) ∧ Real.exp (-(1 : ℝ) * (t : ℝ)) ≤ 1
      exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
        linarith [show (0 : ℝ) ≤ t from t.coe_nonneg])⟩
  have hInt : Integrable (fun w => discountedAt 1 (T w)) P :=
    (integrable_const (1 : ℝ)).mono' ((discountMeasPoint87 1).comp ht).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb (T w)).1]
        exact (hb (T w)).2)
  have hle : ∀ᵐ w ∂P, discountedAt 1 (T w) ≤ (1 : ℝ) := Eventually.of_forall fun w => (hb (T w)).2
  have heq := (integral_eq_iff_of_ae_le hInt (integrable_const (1 : ℝ)) hle).mp (by simpa using hE)
  filter_upwards [heq] with w hw
  cases hwT : T w with
  | top =>
    have hfalse : (0 : ℝ) = 1 := by simpa [hwT,discountedAt] using hw
    norm_num at hfalse
  | coe t =>
    try rw [hwT]
    have htE : Real.exp (-(t : ℝ)) = 1 := by simpa [hwT,discountedAt] using hw
    have ht0 : (t : ℝ) = 0 := by
      have hp : -(t : ℝ) = 0 := Real.exp_injective (by simpa using htE)
      linarith
    have hz : t = 0 := Subtype.ext ht0
    simp [hz]

theorem solution : exercise8_7_iii := by
  intro Ω mΩ P hP D ψ hψ p u x hp hu hx
  obtain ⟨F,A,hA,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let C := NullMeasurableSpace Ω P
  let Q : Measure C := P.completion
  let X : ℝ≥0 → C → ℝ := fun t w => A.X t w
  let L : ℝ≥0 → C → ℝ := fun t w => Function.leftLim (fun s => X s w) t
  haveI : IsProbabilityMeasure Q := ⟨(Measure.completion_apply P univ).trans measure_univ⟩
  haveI : Q.IsComplete := inferInstance
  have hAM (t : ℝ≥0) : Measurable (A.X t) := A.adapted.measurable
  have hCad (w : Ω) : IsCadlag (fun t => A.X t w) := by
    intro t
    refine ⟨A.rightCont w t, ?_⟩
    by_cases ht : t = 0
    · subst t; exact ⟨0, by simp⟩
    · exact A.leftLim w t (pos_iff_ne_zero.mpr ht)
  have hLev := AvramDividend.Classical.avram_bv_residual9_isLevyProcess_of_ae_time_sections
    D.X A.X D.levy A.X_zero hAM (ae_of_all P hCad) (fun t => hA.mono fun _ hw => hw t)
  obtain ⟨hXM,hXL,_⟩ := completed_real_levy_sections P A.X hLev
  have hR (w : C) (t : ℝ≥0) : ContinuousWithinAt (fun s => X s w) (Ici t) t := A.rightCont w t
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hXM hR
  have hL (w : C) (t : ℝ≥0) (ht : 0 < t) : Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)) :=
    tendsto_leftLim_of_tendsto (A.leftLim w t ht)
  have hNoPos (w : C) (t : ℝ≥0) (ht : 0 < t) : X t w ≤ L t w :=
    A.noPosJumps w t (L t w) ht (hL w t ht)
  have hUp0 : (∫ w, discountedAt 1 (tauPlus A.X 0 w) ∂P) = 1 := by
    have HH := (sourceUpperPassageTransformV1 Ω P D ψ hψ).2 1 zero_le_one 0 le_rfl
    simp only [mul_zero,Real.exp_zero] at HH
    calc
      _ = ∫ w, discountedAt 1 (tauPlus D.X 0 w) ∂P := by
        apply integral_congr_ae
        filter_upwards [hA] with w hw
        simp only [tauPlus,hw]
      _ = _ := HH
  have hTm0 := strictUpperClockMeasurableV1 A.X hAM A.rightCont 0
  have hUp : ∀ᵐ w ∂Q, tauPlus X 0 w = 0 := clockZeroPoint87 P (tauPlus A.X 0) hTm0 hUp0
  have hBefore : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, 0 < t → X t w = -x → tauMinus X (-x) w ≤ (t : WithTop ℝ≥0) :=
    noPointContactBeforeStrictNegativeCrossing P A D hA x hx
  let c := Phi ψ (p+u)
  have hc : 0 ≤ c := ((sourceUpperPassageTransformV1 Ω P D ψ hψ).1 (p+u) (add_nonneg hp hu)).1.2.1.1
  have hPass (z : ℝ) (hz : 0 ≤ z) :
      (∫⁻ w, ENNReal.ofReal (discountedAt (p+u) (tauPlus X z w)) ∂Q) = ENNReal.ofReal (Real.exp (-c*z)) := by
    have he := sourceUpperPassageLIntegralActual P A D hA ψ hψ (p+u) z (add_nonneg hp hu) hz
    have hm := strictUpperClockMeasurableV1 X hXM hR z
    exact ((completion_real_integral_agreement P (fun w => discountedAt (p+u) (tauPlus A.X z w))
      ((discountMeasPoint87 (p+u)).comp hm)).2).trans he
  obtain ⟨hmL,hmR,heq⟩ := actual_negative_point_two_discount_means_complete Q X L hXL hJ hR hL hNoPos hUp
    p u x c hp hu hx hc hBefore hPass
  have hCL := (completion_real_integral_agreement P (hitTwoTimePayoff A.X p u x) hmL).1
  have hCR := (completion_real_integral_agreement P (downEsscherPayoff A.X p c x) hmR).1
  have main : (∫ w, hitTwoTimePayoff A.X p u x w ∂P) = ∫ w, downEsscherPayoff A.X p c x w ∂P :=
    hCL.symm.trans (heq.trans hCR)
  calc
    _ = ∫ w, hitTwoTimePayoff A.X p u x w ∂P := by
      apply integral_congr_ae
      filter_upwards [hA] with w hw
      simp only [hitTwoTimePayoff,hitNegative,tauMinus,hw]
    _ = _ := main
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hA] with w hw
      simp only [downEsscherPayoff,downOvershootAtNegativeLevel,tauMinus,c,hw]
