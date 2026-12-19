-- Prove2me | solution 1 for LipStableCA.observation_2_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:53.380601+00:00
-- url     : https://prove2.me/submissions/4f0436be-f8fa-4f60-9ac2-def82c70496d

import Definitions.hex_61.hex_99.Def_LipStableCA_Mechanism
open MeasureTheory
open ProbabilityTheory

open LipStableCA

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

theorem solution {n m : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (κ : Kernel Ξ Ω) [IsMarkovKernel κ]
    (M : Ξ → Mechanism n m Ω) (hM : (Mechanism.mixture M).Measurable)
    (hp : (Mechanism.mixture M).PayMeasurable)
    (hint : ∀ v, IsProfile v → ∀ i, Integrable (fun ω => (Mechanism.mixture M).pay v ω i) (μ.compProd κ)) :
    ((∀ᵐ ξ ∂μ, (M ξ).IsTIE (κ ξ)) → (Mechanism.mixture M).IsTIE (μ.compProd κ)) ∧
    ((∀ᵐ ξ ∂μ, (M ξ).IsExPostIR (κ ξ)) → (Mechanism.mixture M).IsExPostIR (μ.compProd κ)) := by
  constructor
  · intro h
    refine ⟨hint, ?_⟩
    intro i v u hv hu
    let w := Function.update v i u
    have hw : IsProfile w := valid_update hv i hu
    let f := fun t (ω : Ξ × Ω) => v i (((Mechanism.mixture M).alloc t ω).1 i) -
      (Mechanism.mixture M).pay t ω i
    have hi : ∀ t, IsProfile t → Integrable (f t) (μ.compProd κ) := fun t ht =>
      (law_int _ (hM t ht) (fun S => v i (S.1 i))).sub (hint t ht i)
    apply sub_nonneg.mp
    change 0 ≤ (∫ ω, f v ω ∂(μ.compProd κ)) - ∫ ω, f w ω ∂(μ.compProd κ)
    have hd : Integrable (fun ω => f v ω - f w ω) (μ.compProd κ) := (hi v hv).sub (hi w hw)
    rw [← integral_sub (hi v hv) (hi w hw), Measure.integral_compProd hd]
    apply integral_nonneg_of_ae
    filter_upwards [h, ((Measure.integrable_compProd_iff (hi v hv).aestronglyMeasurable).mp (hi v hv)).1,
      ((Measure.integrable_compProd_iff (hi w hw).aestronglyMeasurable).mp (hi w hw)).1] with ξ hξ hv' hw'
    rw [integral_sub hv' hw']
    exact sub_nonneg.mpr (hξ.2 i v u hv hu)
  · intro h v hv i
    apply (Measure.ae_compProd_iff ?_).mpr
    · filter_upwards [h] with ξ hξ
      exact hξ v hv i
    · exact measurableSet_le measurable_const
        (((measurable_of_finite (fun T : Alloc n m => v i (T.1 i))).comp (hM v hv)).sub (hp v hv i))
