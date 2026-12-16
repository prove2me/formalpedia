-- Prove2me | solution 1 for GlobalTheory.RowVolZero.transport_haar_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:35:01.501484+00:00
-- url     : https://prove2.me/submissions/61520555-6e8b-40de-b640-1cae46a9312c

import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Basic
open MeasureTheory
theorem solution {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (ΓG : Subgroup G) (ΓH : Subgroup H) [Countable ΓG] (e : H ≃ₜ* G)
    (hΓ : ∀ x, x ∈ ΓG → e.symm x ∈ ΓH) (hΓ' : ∀ y, y ∈ ΓH → e y ∈ ΓG) (ν : Measure G) [ν.IsHaarMeasure] (μ : Measure H)
    (hνμ : ν = μ.map e) (𝓕 : Set G) (h𝓕 : IsFundamentalDomain ΓG 𝓕 ν) (𝓕H : Set H)
    (h𝓕H : IsFundamentalDomain ΓH 𝓕H μ) (f : G → ℂ) (hf : ∀ γ ∈ ΓG, ∀ g, f (γ * g) = f g) :
    ∫ g in 𝓕, f g ∂ν = ∫ x in 𝓕H, f (e x) ∂μ := by
  let m := e.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving m μ ν := ⟨m.measurable, hνμ.symm⟩
  let es : ΓG ≃ ΓH :=
    { toFun := fun g => ⟨e.symm g, hΓ g g.property⟩
      invFun := fun h => ⟨e h, hΓ' h h.property⟩
      left_inv := fun g => Subtype.ext (e.apply_symm_apply g)
      right_inv := fun h => Subtype.ext (e.symm_apply_apply h) }
  have hp' : MeasurePreserving m.symm ν μ := by
    refine ⟨m.symm.measurable, ?_⟩
    rw [hνμ]
    exact m.map_symm_map
  have hi : IsFundamentalDomain ΓG (m '' 𝓕H) ν :=
    h𝓕H.image_of_equiv m.toEquiv hp'.quasiMeasurePreserving es (by
      intro g x
      change e (e.symm (g : G) * x) = (g : G) * e x
      rw [map_mul, e.apply_symm_apply])
  calc
    ∫ g in 𝓕, f g ∂ν = ∫ g in m '' 𝓕H, f g ∂ν :=
      h𝓕.setIntegral_eq hi (fun g x => hf g g.property x)
    _ = ∫ x in 𝓕H, f (e x) ∂μ :=
      hp.setIntegral_image_emb m.measurableEmbedding f 𝓕H
