-- Prove2me | solution 1 for AlgebraicGeometry.Etale.bijective_pullback_map_thickening
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:02.113048+00:00
-- url     : https://prove2.me/submissions/51d20fb2-bb8b-4d5f-80fb-e059ca599f26

import Mathlib
import Theorems.hex_61.hex_c3.Thm_AlgebraicGeometry_Etale_exists_section_lift_thickening
import Theorems.hex_41.hex_d2.Thm_AlgebraicGeometry_Etale_hom_ext_of_surjective_precomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Etale.bijective_pullback_map_thickening`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Morphisms into an étale scheme are determined over a thickening -/
theorem _root_.solution
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    (Y X : Over S) [Etale X.hom] :
    Function.Bijective
      ((Over.pullback i).map : (Y ⟶ X) →
        ((Over.pullback i).obj Y ⟶ (Over.pullback i).obj X)) := by
  let pr : pullback Y.hom i ⟶ Y.left := pullback.fst Y.hom i
  let surjectiveBaseChange : Surjective pr := inferInstance
  let closedBaseChange : IsClosedImmersion pr := inferInstance
  constructor
  · intro a b hMap
    apply Over.OverMorphism.ext
    apply AlgebraicGeometry.Etale.hom_ext_of_surjective_precomp pr X.hom Y.hom
      a.left b.left (Over.w a) (Over.w b)
    have hProjected := congrArg
      (fun k : (Over.pullback i).obj Y ⟶ (Over.pullback i).obj X =>
        k.left ≫ pullback.fst X.hom i) hMap
    simpa only [Over.pullback_map_left, pullback.lift_fst] using hProjected
  · intro k
    let a0 : pullback Y.hom i ⟶ X.left := k.left ≫ pullback.fst X.hom i
    have hA0 : a0 ≫ X.hom = pr ≫ Y.hom := by
      calc
        a0 ≫ X.hom = k.left ≫ (pullback.fst X.hom i ≫ X.hom) :=
          Category.assoc _ _ _
        _ = k.left ≫ (pullback.snd X.hom i ≫ i) :=
          congrArg (fun v => k.left ≫ v) (pullback.condition (f := X.hom) (g := i))
        _ = (k.left ≫ pullback.snd X.hom i) ≫ i := (Category.assoc _ _ _).symm
        _ = pullback.snd Y.hom i ≫ i := congrArg (fun v => v ≫ i) (Over.w k)
        _ = pr ≫ Y.hom := (pullback.condition (f := Y.hom) (g := i)).symm
    let s0 : pullback Y.hom i ⟶ pullback X.hom Y.hom := pullback.lift a0 pr hA0
    obtain ⟨s, hSection, hReduction⟩ :=
      AlgebraicGeometry.Etale.exists_section_lift_thickening pr
        (pullback.snd X.hom Y.hom) s0 (pullback.lift_snd _ _ _)
    let a : Y.left ⟶ X.left := s ≫ pullback.fst X.hom Y.hom
    have hA : a ≫ X.hom = Y.hom := by
      calc
        a ≫ X.hom = s ≫ (pullback.fst X.hom Y.hom ≫ X.hom) := Category.assoc _ _ _
        _ = s ≫ (pullback.snd X.hom Y.hom ≫ Y.hom) :=
          congrArg (fun v => s ≫ v) (pullback.condition (f := X.hom) (g := Y.hom))
        _ = (s ≫ pullback.snd X.hom Y.hom) ≫ Y.hom := (Category.assoc _ _ _).symm
        _ = Y.hom := by rw [hSection, Category.id_comp]
    refine ⟨Over.homMk a hA, ?_⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      change pr ≫ (s ≫ pullback.fst X.hom Y.hom) = a0
      rw [← Category.assoc, hReduction, pullback.lift_fst]
    · refine (pullback.lift_snd _ _ _).trans ?_
      exact (Over.w k).symm
end

end
