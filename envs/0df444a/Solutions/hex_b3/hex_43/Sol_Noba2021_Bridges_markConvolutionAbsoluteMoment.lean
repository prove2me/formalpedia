-- Prove2me | solution 1 for Noba2021.Bridges.markConvolutionAbsoluteMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:20:22.189659+00:00
-- url     : https://prove2.me/submissions/d0c12cde-9eea-4c22-8460-78484222c40f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    ∀ n : ℕ, IsProbabilityMeasure (W n) ∧ Integrable (fun z : ℝ => z) (W n) ∧
      (∫ z, |z| ∂W n)≤(n:ℝ)*(∫ z, |z| ∂μ) := by
  dsimp only
  let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
  change ∀ n, IsProbabilityMeasure (W n) ∧ Integrable (fun z : ℝ => z) (W n) ∧
      (∫ z, |z| ∂W n)≤(n:ℝ)*(∫ z, |z| ∂μ)
  intro n
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac (0:ℝ)) ∧ Integrable (fun z : ℝ => z) (Measure.dirac 0) ∧ _
    exact ⟨inferInstance,integrable_dirac (by simp),by simp [W]⟩
  | succ n ih =>
    obtain ⟨hP,hI,hM⟩ := ih
    letI : IsProbabilityMeasure (W n) := hP
    letI hFin : IsFiniteMeasure (W n) := ⟨by rw [hP.measure_univ]; exact ENNReal.one_lt_top⟩
    change IsProbabilityMeasure (W n∗μ) ∧ Integrable (fun z : ℝ => z) (W n∗μ) ∧
      (∫ z, |z| ∂(W n∗μ))≤((n+1:ℕ):ℝ)*(∫ z, |z| ∂μ)
    have hProb : IsProbabilityMeasure (W n∗μ) := by
      constructor
      change (Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((W n).prod μ)) univ=1
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,← univ_prod_univ,Measure.prod_prod,hP.measure_univ,measure_univ,mul_one]
    let F (z : ℝ × ℝ) := z.1+z.2
    have hF : Measurable F := measurable_fst.add measurable_snd
    have hI₁ : Integrable (fun p : ℝ × ℝ => p.1) ((W n).prod μ) := hI.comp_fst μ
    have hI₂ : Integrable (fun p : ℝ × ℝ => p.2) ((W n).prod μ) := @Integrable.comp_snd ℝ ℝ ℝ _ _ μ _ _ (fun z => z) hμ (W n) hFin
    have hI' : Integrable F ((W n).prod μ) := hI₁.add hI₂
    have hMap : Integrable (fun z : ℝ => z) (W n∗μ) := by
      change Integrable (fun z : ℝ => z) (Measure.map F ((W n).prod μ))
      exact (integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable).mpr hI'
    have hAbs₂ := hI₂.abs
    refine ⟨hProb,hMap,?_⟩
    have hJ := integral_map hF.aemeasurable (measurable_abs.aestronglyMeasurable
      (μ := Measure.map F ((W n).prod μ)))
    change (∫ z, |z| ∂(W n∗μ)) = ∫ z : ℝ × ℝ, |F z| ∂((W n).prod μ) at hJ
    rw [hJ]
    calc
      _ ≤ ∫ z : ℝ × ℝ, |z.1|+|z.2| ∂((W n).prod μ) :=
        integral_mono hI'.abs ((hI.abs.comp_fst μ).add hAbs₂)
          (fun z => abs_add_le z.1 z.2)
      _ = (∫ z, |z| ∂W n)+(∫ z, |z| ∂μ) := by
        rw [integral_add (hI.abs.comp_fst μ) hAbs₂,
          integral_prod,integral_prod_symm]
        · simp
        · exact hAbs₂
        · exact hI.abs.comp_fst μ
      _ ≤ _ := by push_cast; linarith
