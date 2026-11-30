-- Prove2me | solution 1 for BertsekasShreve.BorelFinite.prop7_46_umeasurable_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:46:34.24481+00:00
-- url     : https://prove2.me/submissions/cd00b23f-c945-4fd8-8b73-fb23fac4e458

import Mathlib
import Definitions.hex_02.hex_1c.Def_BertsekasShreve_BorelFinite_Model

namespace BertsekasShreve.BorelFinite

open MeasureTheory ProbabilityTheory Set

/-- A universally measurable function is null-measurable for every probability measure. -/
lemma UMeasurable.nullMeasurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {g : X → Z} (hg : UMeasurable g) (p : Measure X) [hp : IsProbabilityMeasure p] :
    NullMeasurable g p :=
  fun _ hs => hg hs p hp

/-- A universally measurable function into a countably generated space is a.e.-measurable for
every probability measure. -/
lemma UMeasurable.aemeasurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z]
    {g : X → Z} (hg : UMeasurable g) (p : Measure X) [IsProbabilityMeasure p] :
    AEMeasurable g p :=
  (hg.nullMeasurable p).aemeasurable

/-- A function that is a.e.-measurable for every probability measure is universally
measurable. -/
lemma umeasurable_of_forall_aemeasurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {g : X → Z} (h : ∀ p : Measure X, IsProbabilityMeasure p → AEMeasurable g p) :
    UMeasurable g :=
  fun _ hs p hp => (h p hp).nullMeasurable hs

/-- A countably generated measurable space has a countable generating π-system of measurable
sets. -/
lemma exists_countable_isPiSystem_generateFrom (Y : Type*) [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] :
    ∃ S : Set (Set Y), S.Countable ∧ IsPiSystem S ∧
      ‹MeasurableSpace Y› = MeasurableSpace.generateFrom S ∧ ∀ s ∈ S, MeasurableSet s := by
  set T := MeasurableSpace.countableGeneratingSet Y
  have hmeas : ∀ s ∈ (fun t => ⋂₀ t) '' {t : Set (Set Y) | t.Finite ∧ t ⊆ T},
      MeasurableSet s := by
    rintro _ ⟨t, ⟨htf, hts⟩, rfl⟩
    exact htf.measurableSet_sInter fun s hs =>
      MeasurableSpace.measurableSet_countableGeneratingSet (hts hs)
  refine ⟨(fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ T},
    (Set.countable_ofPred_finite_subset MeasurableSpace.countable_countableGeneratingSet).image _,
    ?_, ?_, hmeas⟩
  · rintro _ ⟨t₁, ⟨h1f, h1s⟩, rfl⟩ _ ⟨t₂, ⟨h2f, h2s⟩, rfl⟩ _
    exact ⟨t₁ ∪ t₂, ⟨h1f.union h2f, union_subset h1s h2s⟩, sInter_union _ _⟩
  · apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Y)]
      apply MeasurableSpace.generateFrom_mono
      intro s hs
      exact ⟨{s}, ⟨finite_singleton s, singleton_subset_iff.2 hs⟩, sInter_singleton s⟩
    · exact MeasurableSpace.generateFrom_le hmeas

/-- **Borel modification of a universally measurable kernel.** For every probability measure `p`
on `X`, a universally measurable stochastic kernel agrees `p`-a.e. with a Markov kernel. -/
lemma UMKernel.exists_kernel_ae_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (q : UMKernel X Y) (p : Measure X)
    [IsProbabilityMeasure p] :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂p, κ x = q.toFun x := by
  classical
  obtain ⟨S, hSc, hSpi, hgen, hSm⟩ := exists_countable_isPiSystem_generateFrom Y
  have hae : ∀ s ∈ S, AEMeasurable (fun x => q.toFun x s) p := fun s hs =>
    (q.um s (hSm s hs)).aemeasurable p
  choose! g hg hgeq using hae
  set B := {x | ∃ s ∈ S, q.toFun x s ≠ g s x}
  have hB : p B = 0 := by
    have : B = ⋃ s ∈ S, {x | q.toFun x s ≠ g s x} := by ext; simp [B]
    rw [this, measure_biUnion_null_iff hSc]
    intro s hs
    exact ae_iff.1 (hgeq s hs)
  set E := (toMeasurable p B)ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable p B).compl
  have hEae : ∀ᵐ x ∂p, x ∈ E := by
    rw [ae_iff]; simp [E, measure_toMeasurable, hB]
  have hEgood : ∀ x ∈ E, ∀ s ∈ S, q.toFun x s = g s x := fun x hx s hs => by
    by_contra h; exact hx (subset_toMeasurable p B ⟨s, hs, h⟩)
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure p
  have := q.isProb
  let μ : X → Measure Y := fun x => if x ∈ E then q.toFun x else q.toFun x₀
  have hμprob : ∀ x, IsProbabilityMeasure (μ x) := fun x => by
    simp only [μ]; split_ifs <;> infer_instance
  have hμm : Measurable μ := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hSpi ?_
    intro s hs
    have : (fun x => μ x s) = E.piecewise (g s) (fun _ => q.toFun x₀ s) := by
      ext x
      by_cases hx : x ∈ E
      · simp [μ, hx, hEgood x hx s hs]
      · simp [μ, hx]
    rw [this]; exact (hg s hs).piecewise hEm measurable_const
  refine ⟨⟨μ, hμm⟩, ⟨fun x => hμprob x⟩, ?_⟩
  filter_upwards [hEae] with x hx
  simp [μ, hx]

/-- For every probability measure `p`, `x ↦ ∫⁻ f(x,·) dq(·|x)` is `p`-a.e.-measurable. -/
lemma UMKernel.aemeasurable_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (q : UMKernel X Y) (f : X × Y → ENNReal) (hf : UMeasurable f) (p : Measure X)
    [IsProbabilityMeasure p] :
    AEMeasurable (fun x => ∫⁻ y, f (x, y) ∂(q.toFun x)) p := by
  obtain ⟨κ, hκ, hκq⟩ := q.exists_kernel_ae_eq p
  have := hκ
  have hfm : AEMeasurable f (p ⊗ₘ κ) := hf.aemeasurable _
  refine ⟨fun x => ∫⁻ y, hfm.mk f (x, y) ∂κ x, hfm.measurable_mk.lintegral_kernel_prod_right', ?_⟩
  filter_upwards [hκq, Measure.ae_ae_of_ae_compProd hfm.ae_eq_mk] with x hx1 hx2
  rw [← hx1]
  exact lintegral_congr_ae hx2

end BertsekasShreve.BorelFinite

open BertsekasShreve.BorelFinite

theorem solution {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (q : UMKernel X Y) (f : X × Y → ENNReal) (hf : UMeasurable f) :
    UMeasurable (fun x => ∫⁻ y, f (x, y) ∂(q.toFun x)) :=
  umeasurable_of_forall_aemeasurable fun p _ => q.aemeasurable_lintegral f hf p
