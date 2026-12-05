-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_stable_completed_model
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:43:35.366604+00:00
-- url     : https://prove2.me/submissions/2a5e9836-76d2-4b2e-9b67-4c3e021cb6b6

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (α : ℝ)
    (hStable : IsLaplaceExponent (SpectrallyNegativeModel.toData P D)
      (fun β : ℝ => β ^ α)) :
    let Pc := P.completion
    IsRealLevyProcess Pc D.X ∧
    (∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ w, Real.exp (β * D.X t w) ∂Pc) = Real.exp ((t : ℝ) * β ^ α)) ∧
    (∀ (t : ℝ≥0) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * D.X t w) : ℂ)) ∂Pc) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * (-Kyprianou.Ch01.levyTripleExponent D.triplet θ))) := by
  classical
  let Pc := P.completion
  have hstart (w : Ω) : D.X 0 w = 0 := congrFun D.levy.start_zero w
  have he (t : ℝ≥0) : AEMeasurable (D.X t) P := by
    have ht := (D.levy.stationary_increments (0 : ℝ≥0) t).aemeasurable_fst
    rw [zero_add] at ht
    change AEMeasurable (fun w => D.X t w - D.X 0 w) P at ht
    simpa only [hstart, sub_zero] using ht
  have hm (t : ℝ≥0) : @Measurable (NullMeasurableSpace Ω P) ℝ _ _ (D.X t) :=
    (he t).nullMeasurable
  have hi (s t : ℝ≥0) : AEMeasurable (fun w => D.X (s+t) w - D.X s w) P :=
    (he (s+t)).sub (he s)
  have hmap (f : Ω → ℝ) (hf : AEMeasurable f P) :
      @Measure.map (NullMeasurableSpace Ω P) ℝ _ _ (fun w => f w) Pc = P.map f := by
    ext B hB
    have hc : @Measurable (NullMeasurableSpace Ω P) ℝ _ _ (fun w => f w) :=
      hf.nullMeasurable
    exact (Measure.map_apply hc hB).trans
      (Measure.map_apply_of_aemeasurable hf hB).symm
  refine ⟨⟨hm, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ae_of_all _ hstart
  · intro s t
    rw [hmap _ (hi s t), hmap _ (he t)]
    have hh := (D.levy.stationary_increments s t).map_eq
    change P.map (fun w => D.X (s+t) w - D.X s w) =
      P.map (fun w => D.X t w - D.X 0 w) at hh
    simpa only [hstart, sub_zero] using hh
  · intro n t ht B hB
    have h := (D.levy.indep_increments n t ht.monotone).measure_inter_preimage_eq_mul
      Finset.univ (fun i _ => hB i)
    change P {w | ∀ i : Fin n,
      D.X (t i.succ) w - D.X (t i.castSucc) w ∈ B i} =
        ∏ i : Fin n, P {w | D.X (t i.succ) w - D.X (t i.castSucc) w ∈ B i}
    convert h using 1
    · congr 1
      ext w
      simp [increment]
    · rfl
  · exact D.levy.cadlag_ae.mono fun w hw t =>
      ⟨(hw t).1, Or.inr (hw t).2⟩
  · intro t β hβ
    have hG : Measurable (fun z : ℝ => Real.exp (β * z)) := by fun_prop
    rw [← integral_map (hm t).aemeasurable hG.aestronglyMeasurable,
      hmap _ (he t), integral_map (he t) hG.aestronglyMeasurable]
    have hMg := source_result81_law_positive_mgf Ω P D t β hβ
    have hMg1 := (source_result81_law_positive_mgf Ω P D 1 β hβ).2
    have hEq := (hStable β 1 hβ zero_lt_one).2
    change β ^ α = Real.log (∫ w, Real.exp (β * D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at hEq
    rw [hMg1] at hEq
    simp only [NNReal.coe_one, one_mul, div_one, Real.log_exp] at hEq
    rw [hMg.2, hEq]
  · intro t θ
    have hG : Measurable (fun z : ℝ => Complex.exp (Complex.I * (↑(θ*z) : ℂ))) := by fun_prop
    rw [← integral_map (hm t).aemeasurable hG.aestronglyMeasurable, hmap _ (he t)]
    have hChar := D.characteristic t θ
    rw [charFun_apply_real] at hChar
    simpa only [Complex.ofReal_mul, mul_comm Complex.I, neg_mul_neg] using hChar
