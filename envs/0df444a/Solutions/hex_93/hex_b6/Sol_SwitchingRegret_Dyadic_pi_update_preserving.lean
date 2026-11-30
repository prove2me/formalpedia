-- Prove2me | solution 1 for SwitchingRegret.Dyadic.pi_update_preserving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:28.674662+00:00
-- url     : https://prove2.me/submissions/5b3de77e-c0e6-4075-be7e-c50049b397be

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.Prob

theorem Prob_resample_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i0 : ι) (f : (∀ i, α i) → ENNReal) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(Measure.pi μ) = ∫⁻ ω, (∫⁻ y, f (Function.update ω i0 y) ∂μ i0) ∂(Measure.pi μ) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  set G : (∀ i, α i) → ENNReal := fun ω => ∫⁻ y, f (Function.update ω i0 y) ∂μ i0 with hG
  have hGm : Measurable G := by
    have : Measurable (fun p : (∀ i, α i) × α i0 => f (Function.update p.1 i0 p.2)) :=
      hf.comp measurable_update'
    exact this.lintegral_prod_right'
  have hGG : (fun ω => ∫⁻ y, G (Function.update ω i0 y) ∂μ i0) = G := by
    funext ω
    simp only [hG, Function.update_idem]
    rw [lintegral_const, measure_univ, mul_one]
  have huniv : (Finset.univ : Finset ι) = insert i0 (Finset.univ.erase i0) := by
    simp
  have h1 := congrFun (lmarginal_univ (μ := μ) (f := f)) x
  have h2 := congrFun (lmarginal_univ (μ := μ) (f := G)) x
  rw [← h1, ← h2, huniv, lmarginal_insert' _ hf (Finset.notMem_erase i0 _),
    lmarginal_insert' _ hGm (Finset.notMem_erase i0 _), hGG]

end SwitchingRegret.Dyadic.Prob

open SwitchingRegret.Dyadic.Prob

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] (i0 : ι)
    (φ : α i0 × β → α i0) (hφ : MeasurePreserving φ ((μ i0).prod ν) (μ i0)) :
    MeasurePreserving (fun p : (∀ i, α i) × β => Function.update p.1 i0 (φ (p.1 i0, p.2)))
      ((Measure.pi μ).prod ν) (Measure.pi μ) := by
  have hFm : Measurable (fun p : (∀ i, α i) × β => Function.update p.1 i0 (φ (p.1 i0, p.2))) := by
    have h2 : Measurable (fun p : (∀ i, α i) × β => (p.1, φ (p.1 i0, p.2))) :=
      measurable_fst.prodMk (hφ.measurable.comp
        (((measurable_pi_apply i0).comp measurable_fst).prodMk measurable_snd))
    exact measurable_update'.comp h2
  refine ⟨hFm, ?_⟩
  ext S hS
  rw [Measure.map_apply hFm hS, Measure.prod_apply (hFm hS)]
  -- right side
  have hind : Measurable (S.indicator (1 : (∀ i, α i) → ENNReal)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hS,
    Prob_resample_lintegral μ i0 _ hind]
  have hm : Measurable (fun ω : ∀ i, α i =>
      ν (Prod.mk ω ⁻¹' ((fun p : (∀ i, α i) × β =>
        Function.update p.1 i0 (φ (p.1 i0, p.2))) ⁻¹' S))) :=
    measurable_measure_prodMk_left (hFm hS)
  rw [Prob_resample_lintegral μ i0 _ hm]
  congr 1
  funext ω
  have hT : MeasurableSet {a : α i0 | Function.update ω i0 a ∈ S} :=
    (measurable_update ω) hS
  have e1 : ∫⁻ y, S.indicator 1 (Function.update ω i0 y) ∂μ i0 =
      μ i0 {a | Function.update ω i0 a ∈ S} := by
    rw [← lintegral_indicator_one hT]
    rfl
  rw [e1]
  have e2 : ∀ y : α i0, ν (Prod.mk (Function.update ω i0 y) ⁻¹' ((fun p : (∀ i, α i) × β =>
        Function.update p.1 i0 (φ (p.1 i0, p.2))) ⁻¹' S)) =
      ν (Prod.mk y ⁻¹' (φ ⁻¹' {a | Function.update ω i0 a ∈ S})) := by
    intro y
    congr 1
    ext b
    simp [Function.update_idem]
  simp_rw [e2]
  rw [← Measure.prod_apply (hφ.measurable hT), hφ.measure_preimage hT.nullMeasurableSet]
