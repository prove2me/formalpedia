-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyRestartBoundedStoppedRewardV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:55.523451+00:00
-- url     : https://prove2.me/submissions/d9ba4495-2c4d-4f77-b03c-3dcf414d7950

import Theorems.hex_fe.hex_76.Thm_Kyprianou_Ch05_levyStoppedStateFutureProductV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t))
    (v : Ω → WithTop ℝ≥0) (hv : IsStoppingTime F v)
    (H : Ω → ℝ) (hH : Measurable[hv.measurableSpace] H)
    (hB : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (hzero : ∀ ω, v ω = ⊤ → H ω = 0)
    (R : (ℝ≥0 → ℝ) → ℝ) (hR : Measurable R) (hRB : ∀ f, 0 ≤ R f ∧ R f ≤ 1) :
    let r (ω : Ω) : ℝ≥0 := (v ω).untopD 0
    let Y (ω : Ω) (t : ℝ≥0) : ℝ := X (r ω + t) ω - X (r ω) ω
    Integrable (fun ω => H ω * R (Y ω)) P ∧
      (∫ ω, H ω * R (Y ω) ∂P) = (∫ ω, H ω ∂P) * (∫ ω, R (fun t => X t ω) ∂P) := by
  classical
  let r (ω : Ω) : ℝ≥0 := (v ω).untopD 0
  let Y (ω : Ω) (t : ℝ≥0) : ℝ := X (r ω + t) ω - X (r ω) ω
  let Z (ω : Ω) (t : ℝ≥0) : ℝ := X t ω
  let E : Set Ω := {ω | v ω ≠ ⊤}
  let μ := P.restrict E
  have hE : MeasurableSet E := hv.measurable' (measurableSet_singleton ⊤).compl
  have hZ : Measurable Z := measurable_pi_lambda _ hXm
  have hHg : Measurable H := hH.mono hv.measurableSpace_le le_rfl
  have hr (ω : Ω) (hω : v ω ≠ ⊤) : v ω = (r ω : WithTop ℝ≥0) := by
    dsimp [r]
    generalize v ω = z at hω ⊢
    cases z with
    | top => exact (hω rfl).elim
    | coe t => rfl
  have hProd : Measure.map (fun ω => (H ω, Y ω)) μ =
      (Measure.map H μ).prod (Measure.map Z P) :=
    Kyprianou.Ch05.levyStoppedStateFutureProductV1 P F X hX hF v hv r hr H hH
  let f : Ω → ℝ := fun ω => H ω * R (Y ω)
  have hmInt : Integrable f μ ∧
      (∫ ω, f ω ∂μ) = (∫ ω, H ω ∂μ) * (∫ ω, R (Z ω) ∂P) := by
    by_cases hz : μ = 0
    · simp [hz]
    have hmass : (((Measure.map H μ).prod (Measure.map Z P)) univ) = μ univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.map_apply hHg MeasurableSet.univ,
        Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
        measure_univ (μ := P), mul_one]
    have hPair : AEMeasurable (fun ω => (H ω, Y ω)) μ := by
      apply AEMeasurable.of_map_ne_zero
      rw [hProd]
      intro hh
      exact hz (Measure.measure_univ_eq_zero.mp (by rw [← hmass, hh]; simp))
    have hC : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.1 * R p.2) :=
      measurable_fst.mul (hR.comp measurable_snd)
    have hf : AEStronglyMeasurable f μ := (hC.comp_aemeasurable hPair).aestronglyMeasurable
    refine ⟨(integrable_const (1 : ℝ)).mono' hf (Eventually.of_forall fun ω => ?_), ?_⟩
    · have hBω := hB ω
      have hRω := hRB (Y ω)
      have h0 : 0 ≤ H ω * R (Y ω) := mul_nonneg hBω.1 hRω.1
      change ‖H ω * R (Y ω)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact (mul_le_mul_of_nonneg_right hBω.2 hRω.1).trans (by simpa only [one_mul] using hRω.2)
    · calc
        _ = ∫ p, p.1 * R p.2 ∂(Measure.map (fun ω => (H ω, Y ω)) μ) :=
          (integral_map hPair hC.aestronglyMeasurable).symm
        _ = ∫ p, p.1 * R p.2 ∂((Measure.map H μ).prod (Measure.map Z P)) := by rw [hProd]
        _ = (∫ x, x ∂Measure.map H μ) * (∫ z, R z ∂Measure.map Z P) :=
          integral_prod_mul (fun x : ℝ => x) R
        _ = _ := by rw [integral_map (f := fun x : ℝ => x) hHg.aemeasurable measurable_id.aestronglyMeasurable,
          integral_map hZ.aemeasurable hR.aestronglyMeasurable]
  have hHsupp : E.indicator H = H := by
    funext ω
    by_cases h : v ω = ⊤ <;> simp [E, Set.indicator_apply, h, hzero, *]
  have hfsupp : E.indicator f = f := by
    funext ω
    by_cases h : v ω = ⊤ <;> simp [E, Set.indicator_apply, h, hzero, f, *]
  change Integrable f P ∧ (∫ ω, f ω ∂P) = (∫ ω, H ω ∂P) * (∫ ω, R (Z ω) ∂P)
  refine ⟨?_, ?_⟩
  · rw [← hfsupp]
    exact IntegrableOn.integrable_indicator hmInt.1 hE
  · have hIf : (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂P := by
      change (∫ ω in E, f ω ∂P) = _
      rw [← integral_indicator hE, hfsupp]
    have hIH : (∫ ω, H ω ∂μ) = ∫ ω, H ω ∂P := by
      change (∫ ω in E, H ω ∂P) = _
      rw [← integral_indicator hE, hHsupp]
    simpa only [hIf, hIH] using hmInt.2
