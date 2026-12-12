-- Prove2me | solution 1 for ExPostPrivacy.gaussian_test_process
-- status  : ACCEPTED   (disprove)
-- author  : @madhavs
-- created : 2026-12-12T05:34:39.410694+00:00
-- url     : https://prove2.me/submissions/5b0fb323-3d59-41cb-97db-fbc79fe833a2

import Theorems.hex_29.hex_e4.Thm_ExPostPrivacy_vector_brownian_grid

open MeasureTheory ProbabilityTheory ExPostPrivacy Filter
open scoped ENNReal NNReal Topology

theorem solution :
    ¬ (∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ)
    (a v : ℝ) (hv : 0 ≤ v) (hne : a ≠ 0 ∨ 0 < v),
    let L := fun (t : ℝ≥0) (w : Ω) =>
      (2*a*B t w + v*(B t w)^2 - a^2*(t : ℝ))/(2*(1+v*(t : ℝ))) -
        Real.log (1+v*(t : ℝ))/2
    (∀ᵐ w ∂μ, L 0 w = 0) ∧
    (∀ᵐ w ∂μ, Continuous (fun t => L t w)) ∧
    (∀ᵐ w ∂μ, Tendsto (fun t => Real.exp (L t w)) atTop (𝓝 0)) ∧
    ∃ F : Filtration ℝ≥0 m, Martingale (fun t w => Real.exp (L t w)) F μ) := by
  intro hall
  obtain ⟨Ω,inst,μ,B,hB,_⟩ := vector_brownian_grid 1
  have hp := hB.1
  let X := fun t w => B t w 0
  have hX : IsBrownianReal X μ := hB.2.2.1 0
  let boolMeas : MeasurableSpace Bool := ⊥
  let e : Ω → Ω ⊕ Bool := Sum.inl
  have he : MeasurableEmbedding e :=
    ⟨Sum.inl_injective,measurable_inl,fun _ hs => hs.inl_image⟩
  let ν := μ.map e
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  let Y := fun t => Sum.elim (X t) (fun b : Bool => if b then (1 : ℝ) else 0)
  have hY : IsBrownianReal Y ν := by
    constructor
    · constructor
      intro I
      let f := fun w => I.restrict (fun t => Y t w)
      have hm : AEMeasurable f ν := he.aemeasurable_map_iff.mpr (hX.hasLaw I).aemeasurable
      refine ⟨hm,?_⟩
      exact (AEMeasurable.map_map_of_aemeasurable hm he.measurable.aemeasurable).trans
        (hX.hasLaw I).map_eq
    · exact he.ae_map_iff.mpr hX.cont
  obtain ⟨_,_,_,F,hF⟩ := hall ν Y hY 1 0 le_rfl (Or.inl one_ne_zero)
  have hm := (hF.1.stronglyMeasurable (i := 0)).measurable.comp
    (measurable_inr (α := Ω) (β := Bool))
  obtain ⟨c,hc⟩ := eq_const_of_measurable_bot hm
  have h := (congrFun hc false).trans (congrFun hc true).symm
  simp [Y] at h
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne h
