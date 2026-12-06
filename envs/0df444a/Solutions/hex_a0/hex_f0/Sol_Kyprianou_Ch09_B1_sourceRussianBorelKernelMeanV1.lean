-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianBorelKernelMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:24:02.218546+00:00
-- url     : https://prove2.me/submissions/b6e943ff-4e96-4679-ab14-4b7964e51940

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

/-- Transfer the computed Bochner mean of the real clock payoff to the
nonnegative Borel path-kernel mean. This does not assert measurability of
the full set of valid sample paths in the raw product path space. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ) [SFinite ν]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H) (z : ℝ)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (v : ℝ → ℝ) (hv : ∀ a ≥ 0, 0 < v a)
    (hMean : ∀ a ≥ 0,
      (∫ p : Ω × ℝ,
        let M := max a (sSup ((fun s : ℝ≥0 => X s p.1) '' Icc 0 p.2.toNNReal))
        if z < M - X p.2.toNNReal p.1 then Real.exp M else 0 ∂P.prod ν) = v a) :
    let ρ := P.map (fun w t => X t w)
    ∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂ν ∂ρ) = ENNReal.ofReal (v a) := by
  intro ρ a ha
  let F : Ω → ℝ≥0 → ℝ := fun w t => X t w
  have hFm : Measurable F := measurable_pi_lambda _ hX
  let K : Ω × ℝ → ℝ≥0∞ := fun p => H ((a,F p.1),p.2)
  have hKm : Measurable K := hHm.comp
    ((measurable_const.prodMk (hFm.comp measurable_fst)).prodMk measurable_snd)
  let G : Ω × ℝ → ℝ := fun p =>
    let M := max a (sSup ((fun s : ℝ≥0 => X s p.1) '' Icc 0 p.2.toNNReal))
    if z < M - X p.2.toNNReal p.1 then Real.exp M else 0
  have hGood' : ∀ᵐ p : Ω × ℝ ∂P.prod ν,
      X 0 p.1 = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s p.1) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s p.1) '' Icc 0 t)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hGood
  have hEq : K =ᵐ[P.prod ν] fun p => ENNReal.ofReal (G p) := by
    filter_upwards [hGood'] with p hp
    have h := hH (F p.1) hp.1 hp.2.1 hp.2.2 a p.2
    change H ((a,F p.1),p.2) = ENNReal.ofReal (G p)
    dsimp [G, F]
    rw [h]
    split
    · rfl
    · rw [ENNReal.ofReal_zero]
  have hGint : Integrable G (P.prod ν) := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ p, G p ∂P.prod ν) = v a from hMean a ha]
    exact (hv a ha).ne'
  have hGpos (p : Ω × ℝ) : 0 ≤ G p := by
    dsimp [G]
    split
    · exact Real.exp_nonneg _
    · rfl
  let L : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun f => ∫⁻ t, H ((a,f),t) ∂ν
  have hLm : Measurable L := (hHm.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  change (∫⁻ f, L f ∂P.map F) = _
  rw [lintegral_map hLm hFm]
  change (∫⁻ w, ∫⁻ t, K (w,t) ∂ν ∂P) = _
  rw [← lintegral_prod K hKm.aemeasurable, lintegral_congr_ae hEq,
    ← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hGpos)]
  exact congrArg ENNReal.ofReal (hMean a ha)
