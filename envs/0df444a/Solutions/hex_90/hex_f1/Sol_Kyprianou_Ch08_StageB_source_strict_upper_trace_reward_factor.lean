-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_strict_upper_trace_reward_factor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:56.239602+00:00
-- url     : https://prove2.me/submissions/462f0757-be81-44b8-9947-114a40b30c47

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_10.hex_18.Thm_Kyprianou_Ch08_StageB_source_strict_upper_trace_reward_factor_complete
import Theorems.hex_28.hex_4d.Thm_Kyprianou_Ch08_StageB_nonnegative_integral_completion
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q r₀ b : ℝ)
    (R : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hR : Measurable (fun f :
      {g : ℝ≥0 → ℝ | (∀ t, ContinuousWithinAt g (Ici t) t) ∧
        ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = g s}} => R f.val)) :
    let U := tauPlus (shifted D.X r₀) b
    let H := fun w => ENNReal.ofReal (strictUpperCycleDiscount D.X q r₀ b w)
    let u := fun w => (U w).untopD (0 : ℝ≥0)
    (∫⁻ w, H w * R (fun t => D.X (u w+t) w - D.X (u w) w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (fun t => D.X t w) ∂P := by
  intro U H u
  obtain ⟨ψ,W,hψ,_,_,_,_,_⟩ := source_result8_1_v2 Ω P D
  obtain ⟨F,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let K := fun w => ENNReal.ofReal (strictUpperCycleDiscount A.X q r₀ b w)
  let T := tauPlus (shifted A.X r₀) b
  let v := fun w => (T w).untopD (0 : ℝ≥0)
  have hKm : Measurable K := (strict_cycle_exit_payoffs_measurable A.X q 0 r₀ b
    (fun _ => A.adapted.measurable) A.rightCont).1.ennreal_ofReal
  have hTv : Measurable T :=
    (strict_passage_extended_clocks_measurable (shifted A.X r₀) b
      (fun _ => measurable_const.add A.adapted.measurable)
      (fun w t => continuousWithinAt_const.add (A.rightCont w t))).1
  have hvm : Measurable v := (WithTop.measurable_untopD 0).comp hTv
  let Path := fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) (_ : Unit) => g t
  have hKH : ∀ w, (∀ t, A.X t w = D.X t w) → K w = H w := by
    intro w hw
    let L := fun g => ENNReal.ofReal (strictUpperCycleDiscount (Path g) q r₀ b ())
    change L (fun t => A.X t w) = L (fun t => D.X t w)
    rw [funext hw]
  have hVu : ∀ w, (∀ t, A.X t w = D.X t w) → v w = u w := by
    intro w hw
    let L := fun g => (tauPlus (shifted (Path g) r₀) b ()).untopD (0 : ℝ≥0)
    change L (fun t => A.X t w) = L (fun t => D.X t w)
    rw [funext hw]
  have hAB (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w} := by
    have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => A.X s w)
      (fun s => (A.rightCont w s).tendsto) (fun s => by
        by_cases hs : 0 < s
        · exact A.leftLim w s hs
        · have he : s=0 := le_antisymm (le_of_not_gt hs) zero_le
          subst s
          have he0 : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            (fun t ht => (not_lt_of_ge (zero_le : 0 ≤ t)) ht)
          exact ⟨0,by simp [he0,nhdsWithin]⟩) t
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,by rintro _ ⟨s,hs,rfl⟩; exact hB ⟨⟨s,zero_le,hs⟩,rfl⟩⟩
  let S : Set (ℝ≥0 → ℝ) := {f | (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}}
  let Z (w : Ω) : S := ⟨fun t => A.X t w, A.rightCont w, hAB w⟩
  let Y (w : Ω) : S := by
    refine ⟨fun t => A.X (v w+t) w - A.X (v w) w, ?_, ?_⟩
    · intro t
      exact ((A.rightCont w (v w+t)).comp (continuous_const.add continuous_id).continuousWithinAt
        (fun _ hs => add_le_add_right (show t ≤ _ from hs) _)).sub continuousWithinAt_const
    · intro t
      obtain ⟨B,hB⟩ := hAB w (v w+t)
      refine ⟨B-A.X (v w) w,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      exact sub_le_sub_right (hB ⟨v w+s,add_le_add_right hs _,rfl⟩) _
  have hRm : Measurable (fun f : S => R f.val) := hR
  have hZm : Measurable Z := Measurable.subtype_mk (measurable_pi_lambda _ fun _ => A.adapted.measurable)
  have hJA := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation A.X
    (fun _ => A.adapted.measurable) A.rightCont
  have hYm : Measurable Y := Measurable.subtype_mk (measurable_pi_lambda _ fun t =>
    (hJA.comp ((hvm.add_const t).prodMk measurable_id)).sub (hJA.comp (hvm.prodMk measurable_id)))
  let J := fun w => R (fun t => D.X (u w+t) w - D.X (u w) w)
  let I := fun w => R (fun t => D.X t w)
  have hJ : AEMeasurable J P := (hRm.comp hYm).aemeasurable.congr (hAX.mono fun w hw => by
    apply congrArg R
    funext t
    change A.X (v w+t) w - A.X (v w) w = D.X (u w+t) w - D.X (u w) w
    rw [hVu w hw,hw,hw])
  have hI : AEMeasurable I P := (hRm.comp hZm).aemeasurable.congr
    (hAX.mono fun w hw => congrArg R (funext hw))
  have hH : AEMeasurable H P := hKm.aemeasurable.congr (hAX.mono hKH)
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  have h := source_strict_upper_trace_reward_factor_complete (NullMeasurableSpace Ω P)
    P.completion Dc q r₀ b R hR
  rw [hX] at h
  change (∫⁻ w, H w * J w ∂P.completion) =
    (∫⁻ w, H w ∂P.completion) * ∫⁻ w, I w ∂P.completion at h
  have hL := nonnegative_integral_completion P (fun w => H w * J w) (hH.mul hJ)
  rw [hL, nonnegative_integral_completion P H hH, nonnegative_integral_completion P I hI] at h
  exact h
