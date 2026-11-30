-- Prove2me | solution 1 for FiniteEnergyPlane.isCompl_prod_map_tangent
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T10:56:20.407163+00:00
-- url     : https://prove2.me/submissions/e73b18cc-a37a-483f-85ce-b2d035a7a289

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions



namespace FiniteEnergyPlane

theorem isCompl_prod_map_tangent_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A K : E →L[ℝ] E) (hA : Function.Injective A)
    (L : Submodule ℝ E) (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    IsCompl (L.prod L) ((L.prod L).map
      ((((A.comp (ContinuousLinearMap.fst ℝ E E)).prod
        (A.comp (ContinuousLinearMap.snd ℝ E E) + K.comp (ContinuousLinearMap.fst ℝ E E))) :
          E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) := by
  set T : E × E →L[ℝ] E × E := (A.comp (ContinuousLinearMap.fst ℝ E E)).prod
    (A.comp (ContinuousLinearMap.snd ℝ E E) + K.comp (ContinuousLinearMap.fst ℝ E E)) with hT
  have hTapp : ∀ x : E × E, T x = (A x.1, A x.2 + K x.1) := fun x => rfl
  have hdis : ∀ a ∈ L, A a ∈ L → a = 0 := by
    intro a ha hAa
    have h0 : A a ∈ L ⊓ L.map (A : E →ₗ[ℝ] E) := ⟨hAa, ⟨a, ha, rfl⟩⟩
    rw [hL.inf_eq_bot, Submodule.mem_bot] at h0
    exact hA (by rw [h0, map_zero])
  have hTinj : Function.Injective T := by
    intro x y hxy
    rw [hTapp, hTapp, Prod.mk.injEq] at hxy
    have h1 : x.1 = y.1 := hA hxy.1
    rw [h1, add_left_inj] at hxy
    exact Prod.ext h1 (hA hxy.2)
  have hdimE : Module.finrank ℝ E = Module.finrank ℝ L + Module.finrank ℝ L := by
    rw [← Submodule.finrank_add_eq_of_isCompl hL]
    congr 1
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (A : E →ₗ[ℝ] E) hA L)).symm
  have hprod : Module.finrank ℝ (L.prod L) = Module.finrank ℝ L + Module.finrank ℝ L := by
    have hr : LinearMap.range (L.subtype.prodMap L.subtype) = L.prod L := by
      rw [LinearMap.range_prodMap, Submodule.range_subtype]
    have hinj : Function.Injective (L.subtype.prodMap L.subtype) := by
      intro x y hxy
      simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at hxy
      exact Prod.ext (Subtype.ext hxy.1) (Subtype.ext hxy.2)
    rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]
  have hmap : Module.finrank ℝ ((L.prod L).map (T : E × E →ₗ[ℝ] E × E)) =
      Module.finrank ℝ (L.prod L) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (T : E × E →ₗ[ℝ] E × E) hTinj
      (L.prod L))).symm
  rw [Submodule.isCompl_iff_disjoint _ _ (by
    rw [hmap, hprod, Module.finrank_prod, hdimE]), Submodule.disjoint_def]
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hT'⟩
  simp only [ContinuousLinearMap.coe_coe, hTapp, Prod.mk.injEq] at hT' ha hb
  obtain ⟨h1, h2⟩ := hT'
  have ha0 : a' = 0 := hdis a' ha' (h1 ▸ ha)
  subst ha0
  simp only [map_zero, add_zero] at h1 h2
  have hb0 : b' = 0 := hdis b' hb' (h2 ▸ hb)
  subst hb0
  simp only [map_zero] at h2
  rw [← h1, ← h2]; rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A K : E →L[ℝ] E) (hA : Function.Injective A)
    (L : Submodule ℝ E) (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    IsCompl (L.prod L) ((L.prod L).map
      ((((A.comp (ContinuousLinearMap.fst ℝ E E)).prod
        (A.comp (ContinuousLinearMap.snd ℝ E E) + K.comp (ContinuousLinearMap.fst ℝ E E))) :
          E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) :=
  isCompl_prod_map_tangent_aux A K hA L hL
