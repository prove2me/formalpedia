-- Prove2me | solution 1 for KleeWalkup67.FiveStep.surroundedBy_Hpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:24:39.391649+00:00
-- url     : https://prove2.me/submissions/6bb5f1da-1016-482f-b9c4-b0c0a2ce9f8f

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_83.hex_1e.Thm_KleeWalkup67_FiveStep_facetsOfFace_Hpoly_eq

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

/-- **Surrounded vertices, in terms of tight rows.**  For a bounded 2-dimensional facet
presentation, a vertex is entirely surrounded by a class `𝓧` of facets iff every row
tight at it has its row face in `𝓧`. -/
theorem surroundedBy_Hpoly_eq_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    (𝓧 : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    surroundedBy c e (Hirsch.Hpoly c e) 𝓧
      = {v | v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) ∧
          ∀ i, i ∈ TightSet c e v → faceOf c e {i} ∈ 𝓧} := by
  classical
  have hfac := facetsOfFace_Hpoly_eq c e hf hb
  ext x
  constructor
  · intro hx
    obtain ⟨hxE, hxK⟩ := hx
    refine ⟨hxE, ?_⟩
    intro i hi
    have hxQ : x ∈ Hirsch.Hpoly c e := extremePoints_subset hxE
    have hxmem : x ∈ faceOf c e {i} := by
      refine ⟨hxQ, ?_⟩
      intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hi
    exact hxK (faceOf c e {i}) (by rw [hfac]; exact ⟨i, rfl⟩) hxmem
  · rintro ⟨hxE, hx⟩
    refine ⟨hxE, ?_⟩
    intro K hK hxK
    rw [hfac] at hK
    obtain ⟨i, rfl⟩ := hK
    exact hx i (hxK.2 i (Finset.mem_singleton_self i))

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Surrounded vertices, in terms of tight rows.**  For a bounded 2-dimensional facet
presentation, a vertex `v` lies in `surroundedBy c e (Hpoly c e) 𝓧` iff it is a vertex of
`Hpoly c e` and every row `i` tight at `v` has `faceOf c e {i} ∈ 𝓧`. -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    (𝓧 : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    KleeWalkup67.FiveStep.surroundedBy c e (Hirsch.Hpoly c e) 𝓧
      = {v | v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e) ∧
          ∀ i, i ∈ KleeWalkup67.FiveStep.TightSet c e v →
            KleeWalkup67.FiveStep.faceOf c e {i} ∈ 𝓧} :=
  surroundedBy_Hpoly_eq_aux c e hf hb 𝓧