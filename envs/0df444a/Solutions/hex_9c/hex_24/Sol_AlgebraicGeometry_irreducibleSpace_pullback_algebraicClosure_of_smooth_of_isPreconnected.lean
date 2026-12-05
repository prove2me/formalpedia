-- Prove2me | solution 1 for AlgebraicGeometry.irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:36.820186+00:00
-- url     : https://prove2.me/submissions/6ad7d639-b3db-4704-b176-0415ff52bc51

import Mathlib
import Theorems.hex_2b.hex_c9.Thm_AlgebraicGeometry_forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_geometricallyConnected_of_smooth_of_section

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Geometric irreducibility of the generic fibre from a rational point -/
theorem _root_.solution
    {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (e₀ : Spec ((Spec (.of R)).residueField (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R))) ⟶ X)
    (he₀ : e₀ ≫ f = (Spec (.of R)).fromSpecResidueField (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R)))
    (hconn : _root_.IsPreconnected (f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of R))})) :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap R (AlgebraicClosure (FractionRing R)))))) := by
  classical
  let η : Spec (.of R) := ⟨⊥, Ideal.isPrime_bot⟩
  have : Smooth (f.fiberToSpecResidueField η) := by
    dsimp only [Scheme.Hom.fiberToSpecResidueField]
    set_option backward.isDefEq.respectTransparency.types false in
    exact MorphismProperty.pullback_snd (P := @Smooth) _ _ inferInstance
  let e : Spec ((Spec (.of R)).residueField η) ⟶ f.fiber η :=
    pullback.lift e₀ (𝟙 _) (by rw [he₀, Category.id_comp])
  have he : e ≫ f.fiberToSpecResidueField η = 𝟙 _ := pullback.lift_snd _ _ _
  have : Nonempty (f.fiber η) := ⟨e (Nonempty.some inferInstance)⟩
  have : PreconnectedSpace (f ⁻¹' {η}) := Subtype.preconnectedSpace hconn
  have : PreconnectedSpace (f.fiber η) := by
    refine ⟨?_⟩
    have h := (isPreconnected_univ (α := f ⁻¹' {η})).image (f.fiberHomeo η).symm
      (f.fiberHomeo η).symm.continuous.continuousOn
    rwa [Set.image_univ_of_surjective (f.fiberHomeo η).symm.surjective] at h
  have : ConnectedSpace (f.fiber η) := { toNonempty := inferInstance }
  have hgc := GlobalTheory.geometricallyConnected_of_smooth_of_section
    ((Spec (.of R)).residueField η) (f.fiber η) (f.fiberToSpecResidueField η) e inferInstance he this
  have : GeometricallyIntegral (f.fiberToSpecResidueField η) :=
    AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyConnected _
  have hgi : GeometricallyIrreducible (f.fiberToSpecResidueField η) := inferInstance
  refine (AlgebraicGeometry.forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField
    f η).mpr hgi _ (algebraMap R (AlgebraicClosure (FractionRing R))) ?_
  show RingHom.ker _ = ⊥
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  intro r hr
  have hinj : Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R))]
    exact (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)
  exact hinj (hr.trans (map_zero _).symm)

end
