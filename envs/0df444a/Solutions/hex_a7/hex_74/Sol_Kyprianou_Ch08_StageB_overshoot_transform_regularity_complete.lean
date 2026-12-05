-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.overshoot_transform_regularity_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:13.124318+00:00
-- url     : https://prove2.me/submissions/29234fc7-5f0c-4e4e-a293-9ea08797e035

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_93.hex_a8.Thm_Kyprianou_Ch08_StageB_actual_down_overshoot_clock
import Theorems.hex_43.hex_28.Thm_Kyprianou_Ch08_StageB_weighted_negative_tilt_analytic
import Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (x : ℝ) :
    let L (p c : ℝ) := ∫ w, downEsscherPayoff D.X p c x w ∂P
    (∀ p c : ℝ, 0 ≤ p → 0 ≤ c → Integrable (downEsscherPayoff D.X p c x) P) ∧
    (∀ p ≥ 0, AnalyticOnNhd ℝ (L p) (Ioi 0) ∧ ContinuousOn (L p) (Ici 0)) ∧
    (∀ c ≥ 0, ContinuousOn (fun p => L p c) (Ici 0)) := by
  classical
  intro L
  let τ := tauMinus (shifted D.X x) 0
  let u : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  let Y (w : Ω) := x + D.X (u w) w
  obtain ⟨_,hτ,hY,hNeg,hEq⟩ := actual_down_overshoot_clock Ω P D ψ hψ x
  change Measurable τ at hτ
  change Measurable Y at hY
  change ∀ᵐ w ∂P, τ w ≠ ⊤ → Y w ≤ 0 at hNeg
  change τ = tauMinus D.X (-x) at hEq
  let E := {w | τ w ≠ ⊤}
  let f := fun w => min 0 (Y w)
  let g := fun w => -((u w : ℝ≥0) : ℝ)
  let K (a : ℝ) (H : Ω → ℝ) := E.indicator fun w => Real.exp (a*H w)
  have hE : MeasurableSet E := (measurableSet_eq_fun hτ measurable_const).compl
  have hfm : Measurable f := measurable_const.min hY
  have hfn : f ≤ 0 := fun _ => min_le_left _ _
  have hgm : Measurable g := (measurable_coe_nnreal_real.comp (hτ.untopD 0)).neg
  have hgn : g ≤ 0 := fun w => neg_nonpos.mpr (u w).coe_nonneg
  have hKm (a : ℝ) {H : Ω → ℝ} (hH : Measurable H) : Measurable (K a H) :=
    ((measurable_const.mul hH).exp).indicator hE
  have hKB (a : ℝ) {H : Ω → ℝ} (ha : 0 ≤ a) (hH : H ≤ 0) (w : Ω) :
      0 ≤ K a H w ∧ K a H w ≤ 1 := by
    by_cases hw : w ∈ E
    · rw [show K a H w = Real.exp (a*H w) from indicator_of_mem hw _]
      exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (hH w))⟩
    · rw [show K a H w = 0 from indicator_of_notMem hw _]
      exact ⟨le_rfl,zero_le_one⟩
  have hKI (a : ℝ) {H : Ω → ℝ} (ha : 0 ≤ a) (hH : H ≤ 0) (hm : Measurable H) :
      Integrable (K a H) P :=
    Integrable.of_bound (hKm a hm).aestronglyMeasurable 1 (ae_of_all P fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hKB a ha hH w).1]; exact (hKB a ha hH w).2)
  have hRep (p c : ℝ) : downEsscherPayoff D.X p c x =ᵐ[P] (fun w => K p g w * Real.exp (c*f w)) := by
    filter_upwards [hNeg] with w hw
    unfold downEsscherPayoff
    rw [← hEq]
    cases ht : τ w with
    | top =>
      have he : w ∉ E := by change ¬ τ w ≠ ⊤; simp [ht]
      rw [show K p g w = 0 from indicator_of_notMem he _,zero_mul]
    | coe s =>
      have he : w ∈ E := by change τ w ≠ ⊤; rw [ht]; exact WithTop.coe_ne_top
      rw [show K p g w = Real.exp (p*g w) from indicator_of_mem he _]
      have hu : u w = s := by unfold u; rw [ht,WithTop.untopD_coe]
      have hf : f w = x + D.X s w := by
        change min 0 (Y w) = _
        rw [min_eq_right (hw he)]
        simp [Y,hu]
      have hg : g w = -(s : ℝ) := by simp [g,hu]
      rw [hf,hg,← Real.exp_add]
      congr 1
      ring
  have hSwap (p c : ℝ) (w : Ω) : K p g w * Real.exp (c*f w) = K c f w * Real.exp (p*g w) := by
    by_cases hw : w ∈ E
    · rw [show K p g w = Real.exp (p*g w) from indicator_of_mem hw _,
        show K c f w = Real.exp (c*f w) from indicator_of_mem hw _, mul_comm]
    · rw [show K p g w = 0 from indicator_of_notMem hw _,
        show K c f w = 0 from indicator_of_notMem hw _,zero_mul,zero_mul]
  have hL (p c : ℝ) : L p c = ∫ w, K p g w * Real.exp (c*f w) ∂P := integral_congr_ae (hRep p c)
  have hR (p c : ℝ) : L p c = ∫ w, K c f w * Real.exp (p*g w) ∂P :=
    (hL p c).trans (integral_congr_ae (ae_of_all P (hSwap p c)))
  refine ⟨?_, ?_, ?_⟩
  · intro p c hp hc
    refine ((hKI p hp hgn hgm).mono' ((hKm p hgm).mul (hfm.const_mul c).exp).aestronglyMeasurable ?_).congr
      (hRep p c).symm
    exact ae_of_all P fun w => by
      change ‖K p g w * Real.exp (c*f w)‖ ≤ K p g w
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKB p hp hgn w).1 (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (hKB p hp hgn w).1
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc (hfn w)))
  · intro p hp
    rw [show L p = (fun c => ∫ w, K p g w * Real.exp (c*f w) ∂P) from funext (hL p)]
    refine ⟨?_,?_⟩
    · exact weighted_negative_tilt_analytic P (K p g) f (hKm p hgm)
        (fun w => (hKB p hp hgn w).1) (hKI p hp hgn hgm) hfm.aemeasurable (ae_of_all P hfn)
    · exact nonnegativeTiltNegativeSupportContinuous P f (K p g) hfm (hKm p hgm)
        (ae_of_all P hfn) (ae_of_all P fun w => (hKB p hp hgn w).1) (hKI p hp hgn hgm)
  · intro c hc
    simpa only [hR] using nonnegativeTiltNegativeSupportContinuous P g (K c f) hgm (hKm c hfm)
      (ae_of_all P hgn) (ae_of_all P fun w => (hKB c hc hfn w).1) (hKI c hc hfn hfm)
