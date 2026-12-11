-- Prove2me | solution 1 for Loeffen2008.Bridges.discountedLiveStepCashBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:28.789358+00:00
-- url     : https://prove2.me/submissions/4e4801fd-17f8-4392-8b86-cd6a6d9e695b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private lemma independentIncrementMaskedTransition {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (Y : Ω → ℝ) (M : Ω → ℝ≥0∞)
    (hY : Measurable[𝓕 s] Y) (hM : Measurable[𝓕 s] M)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, M ω * f (Y ω + (X.X t ω-X.X s ω)) ∂P) =
      ∫⁻ ω, M ω * (∫⁻ w, f (Y ω + X.X (t-s) w) ∂P) ∂P := by
  letI : IsProbabilityMeasure P := X.isProbability
  let U := fun ω => (Y ω,M ω)
  let Z := fun ω => X.X t ω-X.X s ω
  let Z₀ := X.X (t-s)
  have hU : Measurable[𝓕 s] U := hY.prodMk hM
  have hUm : Measurable U := hU.mono (𝓕.le s) le_rfl
  have hXt (r : ℝ≥0) : Measurable (X.X r) := (X.adapted r).mono (𝓕.le r) le_rfl
  have hZ : Measurable Z := (hXt t).sub (hXt s)
  have hZ₀ : Measurable Z₀ := hXt _
  have hInd : IndepFun U Z P := by
    change Indep (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap Z inferInstance) P
    exact (indep_of_indep_of_le_right (X.indepIncrements s t hst)
      (measurable_iff_comap_le.mp hU)).symm
  let K : (ℝ × ℝ≥0∞) × ℝ → ℝ≥0∞ :=
    fun p => p.1.2 * f (p.1.1 + p.2)
  have hK : Measurable K :=
    (measurable_snd.comp measurable_fst).mul
      (hf.comp ((measurable_fst.comp measurable_fst).add measurable_snd))
  have hUZ := hInd.map_prod_eq_prod_map_map hUm.aemeasurable hZ.aemeasurable
  have hEq : P.map Z = P.map Z₀ := (X.stationaryIncrements s t hst).map_eq
  have hUm₀ := hUm.prodMk hZ
  calc
    _ = ∫⁻ p, K p ∂(P.map (fun ω => (U ω,Z ω))) := (lintegral_map hK hUm₀).symm
    _ = ∫⁻ p, K p ∂((P.map U).prod (P.map Z₀)) := by rw [hUZ,hEq]
    _ = ∫⁻ u, ∫⁻ z, K (u,z) ∂(P.map Z₀) ∂(P.map U) := lintegral_prod K hK.aemeasurable
    _ = ∫⁻ ω, ∫⁻ z, K (U ω,z) ∂(P.map Z₀) ∂P :=
      lintegral_map hK.lintegral_prod_right' hUm
    _ = _ := by
      apply lintegral_congr
      intro ω
      have hKw : Measurable (fun z => K (U ω,z)) :=
        hK.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_map hKw hZ₀]
      change (∫⁻ w, M ω * f (Y ω+Z₀ w) ∂P) = _
      exact lintegral_const_mul _ (hf.comp (measurable_const.add hZ₀))

open scoped Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (Y Ynext : Ω → ℝ) (Cash : Ω → ℝ≥0∞)
    (hY : Measurable[𝓕 s] Y) (hYnext : Measurable Ynext) (hCash : Measurable Cash)
    (live next : Set Ω) (hLive : MeasurableSet[𝓕 s] live) (hNext : MeasurableSet next)
    (hInclude : next ⊆ live) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (d₀ d₁ ε : ℝ≥0∞)
    (hPath : ∀ ω ∈ next,
      Cash ω + f (Ynext ω) ≤ f (Y ω + (X.X t ω-X.X s ω)))
    (hStep : ∀ ω ∈ live, d₁*(∫⁻ w, f (Y ω+X.X (t-s) w) ∂P) ≤ d₀*f (Y ω)+ε) :
    (∫⁻ ω, if ω ∈ next then d₁*Cash ω else 0 ∂P) +
      (∫⁻ ω, if ω ∈ next then d₁*f (Ynext ω) else 0 ∂P) ≤
    (∫⁻ ω, if ω ∈ live then d₀*f (Y ω) else 0 ∂P) + ε := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let M : Ω → ℝ≥0∞ := fun ω => if ω ∈ live then 1 else 0
  have hm : Measurable[𝓕 s] M := by
    exact measurable_const.piecewise hLive measurable_const
  have hLm : MeasurableSet live := 𝓕.le s live hLive
  have hYm : Measurable Y := hY.mono (𝓕.le s) le_rfl
  have hF (r : ℝ≥0) : Measurable (X.X r) := (X.adapted r).mono (𝓕.le r) le_rfl
  let G := fun ω => f (Y ω + (X.X t ω-X.X s ω))
  let C := fun ω => if ω ∈ next then d₁ * Cash ω else 0
  let B := fun ω => if ω ∈ next then d₁ * f (Ynext ω) else 0
  let H := fun ω => f (Y ω)
  have hc : Measurable C := (measurable_const.mul hCash).piecewise hNext measurable_const
  have hb : Measurable B := (measurable_const.mul (hf.comp hYnext)).piecewise hNext measurable_const
  have hg : Measurable G := hf.comp (hYm.add ((hF t).sub (hF s)))
  have hM : Measurable M := hm.mono (𝓕.le s) le_rfl
  have Hcond := independentIncrementMaskedTransition X s t hst Y M hY hm f hf
  have hpt : ∀ ω, C ω+B ω ≤ d₁*(M ω*G ω) := by
    intro ω
    by_cases h : ω ∈ next
    · have hL := hInclude h
      simp only [C,B,M,if_pos h,if_pos hL,one_mul,← mul_add,G]
      gcongr
      exact hPath ω h
    · simp [C,B,h]
  have hFor (ω : Ω) : d₁*(M ω*(∫⁻ w, f (Y ω+X.X (t-s) w) ∂P)) ≤
      (if ω ∈ live then d₀*H ω else 0) + ε := by
    by_cases h : ω ∈ live
    · simpa only [M,if_pos h,one_mul,H] using hStep ω h
    · simp [M,h]
  have hInner : Measurable (fun ω => ∫⁻ w, f (Y ω + X.X (t-s) w) ∂P) :=
    (hf.comp ((hYm.comp measurable_fst).add ((hF _).comp measurable_snd))).lintegral_prod_right'
  calc
    (∫⁻ ω, C ω ∂P) + (∫⁻ ω, B ω ∂P) = ∫⁻ ω, C ω+B ω ∂P :=
      (lintegral_add_left hc B).symm
    _ ≤ ∫⁻ ω, d₁*(M ω*G ω) ∂P := lintegral_mono hpt
    _ = d₁ * (∫⁻ ω, M ω*G ω ∂P) := lintegral_const_mul _ (hM.mul hg)
    _ = d₁ * (∫⁻ ω, M ω*(∫⁻ w, f (Y ω+X.X (t-s) w) ∂P) ∂P) := by rw [Hcond]
    _ = ∫⁻ ω, d₁*(M ω*(∫⁻ w, f (Y ω+X.X (t-s) w) ∂P)) ∂P :=
      (lintegral_const_mul _ (hM.mul hInner)).symm
    _ ≤ ∫⁻ ω, (if ω ∈ live then d₀*H ω else 0)+ ε ∂P := lintegral_mono hFor
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
