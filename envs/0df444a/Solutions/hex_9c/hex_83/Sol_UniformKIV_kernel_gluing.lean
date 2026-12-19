-- Prove2me | solution 1 for UniformKIV.kernel_gluing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:46:21.997693+00:00
-- url     : https://prove2.me/submissions/d1c881d4-5e5c-4bc2-ab73-541000c5425e

import Mathlib

open MeasureTheory ProbabilityTheory

namespace Glue

variable {U A Y : Type*} [MeasurableSpace U] [MeasurableSpace A] [MeasurableSpace Y]

/-- The kernel `u ↦ law of (X u a, a)` under `a ∼ α`. -/
noncomputable def graphK (α : Measure A) [IsProbabilityMeasure α] (X : U → A → Y) :
    Kernel U (Y × A) :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const U α).map
    (fun p : U × A => (X p.1 p.2, p.2))

lemma graphK_apply (α : Measure A) [IsProbabilityMeasure α] (X : U → A → Y)
    (hX : Measurable (Function.uncurry X)) (u : U) :
    graphK α X u = α.map (fun a => (X u a, a)) := by
  have hm : Measurable (fun p : U × A => (X p.1 p.2, p.2)) := hX.prodMk measurable_snd
  rw [graphK, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

lemma graphK_markov (α : Measure A) [IsProbabilityMeasure α] (X : U → A → Y)
    (hX : Measurable (Function.uncurry X)) : IsMarkovKernel (graphK α X) := by
  have hm : Measurable (fun p : U × A => (X p.1 p.2, p.2)) := hX.prodMk measurable_snd
  rw [graphK]
  exact Kernel.IsMarkovKernel.map _ hm

theorem side [StandardBorelSpace A] [Nonempty A] [MeasurableSpace.CountablyGenerated Y]
    (α : Measure A) [IsProbabilityMeasure α] (X : U → A → Y)
    (hX : Measurable (Function.uncurry X)) :
    ∃ c : Kernel (U × Y) A, IsMarkovKernel c ∧
      ∀ u, α.map (X u) ⊗ₘ Kernel.sectR c u = α.map (fun a => (X u a, a)) := by
  have := graphK_markov α X hX
  set K := graphK α X
  have hXu : ∀ u, Measurable (X u) := fun u => hX.comp measurable_prodMk_left
  have hgu : ∀ u, Measurable (fun a => (X u a, a)) := fun u => (hXu u).prodMk measurable_id
  refine ⟨K.condKernel, inferInstance, ?_⟩
  intro u
  have h := congrArg (fun k => k u) (Kernel.disintegrate K K.condKernel)
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.fst_apply, graphK_apply α X hX,
    Measure.map_map measurable_fst (hgu u)] at h
  exact h

/-- Consequences of a disintegration of `α` along `f`. -/
theorem ind {Y : Type*} [MeasurableSpace Y] (α : Measure A) [IsProbabilityMeasure α]
    (f : A → Y) (hf : Measurable f) (c : Kernel Y A) [IsMarkovKernel c]
    (hc : α.map f ⊗ₘ c = α.map (fun a => (f a, a))) :
    (∀ s, MeasurableSet s → ∫⁻ x, c x s ∂(α.map f) = α s) ∧
    (∀ S, MeasurableSet S → ∀ᵐ x ∂(α.map f), c x (f ⁻¹' S) = S.indicator 1 x) := by
  have hg : Measurable (fun a => (f a, a)) := hf.prodMk measurable_id
  constructor
  · intro s hs
    have := Measure.compProd_apply_prod (μ := α.map f) (κ := c) MeasurableSet.univ hs
    rw [hc, Measure.map_apply hg (MeasurableSet.univ.prod hs), Measure.restrict_univ] at this
    rw [← this]
    congr 1
    ext a
    simp
  · intro S hS
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (c.measurable_coe (hf hS)) (measurable_one.indicator hS) fun T hT _ => ?_
    have := Measure.compProd_apply_prod (μ := α.map f) (κ := c) hT (hf hS)
    rw [← this, hc, Measure.map_apply hg (hT.prod (hf hS)), lintegral_indicator_one hS,
      Measure.restrict_apply hS, Measure.map_apply hf (hS.inter hT)]
    congr 1
    ext a
    simp [and_comm]

end Glue

theorem solution {U A B Y Y' : Type*} [MeasurableSpace U] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Y'] [StandardBorelSpace A]
    [StandardBorelSpace B] [Nonempty A] [Nonempty B] [MeasurableSpace.CountablyGenerated Y]
    (α : Measure A) [IsProbabilityMeasure α] (β : Measure B) [IsProbabilityMeasure β]
    (X : U → A → Y) (hX : Measurable (Function.uncurry X)) (Z : B → Y') (hZ : Measurable Z)
    (γ : Kernel U (Y × Y')) [IsMarkovKernel γ]
    (h1 : ∀ u, (γ u).map Prod.fst = α.map (X u)) (h2 : ∀ u, (γ u).map Prod.snd = β.map Z) :
    ∃ κ : Kernel U (A × B), IsMarkovKernel κ ∧ (∀ u, (κ u).map Prod.fst = α) ∧
      (∀ u, (κ u).map Prod.snd = β) ∧ ∀ u, (κ u).map (fun p => (X u p.1, Z p.2)) = γ u := by
  obtain ⟨cA, hcA, hA⟩ := Glue.side α X hX
  have hXu : ∀ u, Measurable (X u) := fun u => hX.comp measurable_prodMk_left
  set cB := (β.map (fun b => (Z b, b))).condKernel
  have hB : β.map Z ⊗ₘ cB = β.map (fun b => (Z b, b)) := by
    have h := Measure.disintegrate (β.map (fun b => (Z b, b))) cB
    have hfst : (β.map (fun b => (Z b, b))).fst = β.map Z := Measure.fst_map_prodMk measurable_id
    rwa [hfst] at h
  let η : Kernel (U × (Y × Y')) (A × B) :=
    (cA.comap (fun p => (p.1, p.2.1)) (by fun_prop)) ×ₖ (cB.comap (fun p => p.2.2) (by fun_prop))
  have hη : ∀ u p, η (u, p) = (cA (u, p.1)).prod (cB p.2) := by
    intro u p
    simp only [η, Kernel.prod_apply, Kernel.comap_apply]
  have hκs : ∀ u s, MeasurableSet s →
      (γ ⊗ₖ η).snd u s = ∫⁻ p, (cA (u, p.1)).prod (cB p.2) s ∂γ u := by
    intro u s hs
    rw [Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (measurable_snd hs)]
    simp_rw [hη]
    rfl
  have hIA := fun u => Glue.ind α (X u) (hXu u) (Kernel.sectR cA u) (hA u)
  have hIB := Glue.ind β Z hZ cB hB
  refine ⟨(γ ⊗ₖ η).snd, inferInstance, ?_, ?_, ?_⟩
  · intro u
    ext s hs
    rw [Measure.map_apply measurable_fst hs, hκs _ _ (measurable_fst hs)]
    have : ∀ p : Y × Y', (cA (u, p.1)).prod (cB p.2) (Prod.fst ⁻¹' s) = cA (u, p.1) s := by
      intro p
      rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set B) by ext; simp, Measure.prod_prod,
        measure_univ, mul_one]
    simp_rw [this]
    rw [← (hIA u).1 s hs, ← h1 u]
    simp_rw [Kernel.sectR_apply]
    rw [lintegral_map (f := fun x => cA (u, x) s)
      ((cA.measurable_coe hs).comp measurable_prodMk_left) measurable_fst]
  · intro u
    ext s hs
    rw [Measure.map_apply measurable_snd hs, hκs _ _ (measurable_snd hs)]
    have : ∀ p : Y × Y', (cA (u, p.1)).prod (cB p.2) (Prod.snd ⁻¹' s) = cB p.2 s := by
      intro p
      rw [show Prod.snd ⁻¹' s = (Set.univ : Set A) ×ˢ s by ext; simp, Measure.prod_prod,
        measure_univ, one_mul]
    simp_rw [this]
    rw [← hIB.1 s hs, ← h2 u]
    rw [lintegral_map (f := fun y => cB y s) (cB.measurable_coe hs) measurable_snd]
  · intro u
    have hf : Measurable (fun p : A × B => (X u p.1, Z p.2)) :=
      ((hXu u).comp measurable_fst).prodMk (hZ.comp measurable_snd)
    refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_
      (by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ])
    rintro _ ⟨S, hS, T, hT, rfl⟩
    rw [Measure.map_apply hf (hS.prod hT)]
    rw [show (fun p : A × B => (X u p.1, Z p.2)) ⁻¹' (S ×ˢ T) = (X u ⁻¹' S) ×ˢ (Z ⁻¹' T) from rfl]
    rw [hκs _ _ ((hXu u hS).prod (hZ hT))]
    simp_rw [Measure.prod_prod]
    have eA : ∀ᵐ p ∂(γ u), cA (u, p.1) (X u ⁻¹' S) = S.indicator 1 p.1 := by
      have := (hIA u).2 S hS
      rw [← h1 u] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have eB : ∀ᵐ p ∂(γ u), cB p.2 (Z ⁻¹' T) = T.indicator 1 p.2 := by
      have := hIB.2 T hT
      rw [← h2 u] at this
      exact ae_of_ae_map measurable_snd.aemeasurable this
    rw [← lintegral_indicator_one (hS.prod hT)]
    refine lintegral_congr_ae ?_
    filter_upwards [eA, eB] with p hpA hpB
    rw [hpA, hpB]
    exact Set.indicator_prod_one.symm
