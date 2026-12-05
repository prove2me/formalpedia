-- Prove2me | solution 1 for AlgebraicGeometry.geometricallyConnected_resLE_of_subset_connectedComponentIn
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:34.102169+00:00
-- url     : https://prove2.me/submissions/d13fe3ac-3594-4967-a649-c31172710d40

import Mathlib
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_geometricallyConnected_of_smooth_of_section

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.geometricallyConnected_resLE_of_subset_connectedComponentIn`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private lemma q16g_fiber {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (s : Y)
    (e₀ : Spec (Y.residueField s) ⟶ X) (he₀ : e₀ ≫ f = Y.fromSpecResidueField s)
    (hconn : _root_.IsPreconnected (f ⁻¹' {s})) :
    GeometricallyIrreducible (f.fiberToSpecResidueField s) := by
  have : Smooth (f.fiberToSpecResidueField s) := by
    dsimp only [Scheme.Hom.fiberToSpecResidueField]
    set_option backward.isDefEq.respectTransparency.types false in
    exact MorphismProperty.pullback_snd (P := @Smooth) _ _ inferInstance
  let e : Spec (Y.residueField s) ⟶ f.fiber s := pullback.lift e₀ (𝟙 _) (by rw [he₀, Category.id_comp])
  have he : e ≫ f.fiberToSpecResidueField s = 𝟙 _ := pullback.lift_snd _ _ _
  have : Nonempty (f.fiber s) := ⟨e (Nonempty.some inferInstance)⟩
  have : PreconnectedSpace (f ⁻¹' {s}) := Subtype.preconnectedSpace hconn
  have : PreconnectedSpace (f.fiber s) := by
    refine ⟨?_⟩
    have h := (isPreconnected_univ (α := f ⁻¹' {s})).image (f.fiberHomeo s).symm
      (f.fiberHomeo s).symm.continuous.continuousOn
    rwa [Set.image_univ_of_surjective (f.fiberHomeo s).symm.surjective] at h
  have : ConnectedSpace (f.fiber s) := { toNonempty := inferInstance }
  have hgc := GlobalTheory.geometricallyConnected_of_smooth_of_section
    (Y.residueField s) (f.fiber s) (f.fiberToSpecResidueField s) e inferInstance he this
  have : GeometricallyIntegral (f.fiberToSpecResidueField s) :=
    AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyConnected _
  infer_instance

/-- Opens inside $X^0$ containing the section have geometrically connected fibres -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y)
    (hX0 : IsOpen {x : X | x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))})
    (V : Y.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (hU0 : ∀ x ∈ U, x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)))
    (hσU : ∀ y ∈ V, σ y ∈ U) :
    GeometricallyConnected (f.resLE V U hUV) := by
  classical
  have hfσ : ∀ y, f (σ y) = y := fun y => by rw [← Scheme.Hom.comp_apply, hσ]; rfl
  let W0 : X.Opens := ⟨_, hX0⟩

  have hGI : GeometricallyIrreducible (W0.ι ≫ f) := by
    rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
    intro s
    have hσs : σ s ∈ (W0 : Set X) := by
      show σ s ∈ connectedComponentIn (f ⁻¹' {f (σ s)}) (σ (f (σ s)))
      rw [hfσ]
      exact mem_connectedComponentIn (hfσ s)
    have hrange : Set.range (Y.fromSpecResidueField s ≫ σ) ⊆ Set.range W0.ι := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      exact hσs
    let e₀ := IsOpenImmersion.lift W0.ι (Y.fromSpecResidueField s ≫ σ) hrange
    have he₀ : e₀ ≫ (W0.ι ≫ f) = Y.fromSpecResidueField s := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hσ, Category.comp_id]
    have himg : W0.ι '' ((W0.ι ≫ f) ⁻¹' {s}) = connectedComponentIn (f ⁻¹' {s}) (σ s) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hws : f (W0.ι w) = s := hw
        have := w.2
        change W0.ι w ∈ connectedComponentIn (f ⁻¹' {f (W0.ι w)}) (σ (f (W0.ι w))) at this
        rwa [hws] at this
      · intro hz
        have hzs : f z = s := (connectedComponentIn_subset _ _ hz : z ∈ f ⁻¹' {s})
        have hzW : z ∈ (W0 : Set X) := by
          show z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))
          rw [hzs]
          exact hz
        exact ⟨⟨z, hzW⟩, hzs, rfl⟩
    have hconn : _root_.IsPreconnected ((W0.ι ≫ f) ⁻¹' {s}) := by
      rw [← W0.ι.isOpenEmbedding.toIsInducing.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    exact q16g_fiber (W0.ι ≫ f) s e₀ he₀ hconn

  have hUW : (U : Set X) ⊆ Set.range (((W0.ι ≫ f) ⁻¹ᵁ V).ι ≫ W0.ι) := by
    intro x hx
    have hxW : x ∈ (W0 : Set X) := hU0 x hx
    refine ⟨⟨⟨x, hxW⟩, ?_⟩, rfl⟩
    exact hUV hx
  let j := IsOpenImmersion.lift (((W0.ι ≫ f) ⁻¹ᵁ V).ι ≫ W0.ι) U.ι (by rw [Scheme.Opens.range_ι]; exact hUW)
  have hj : j ≫ (W0.ι ≫ f) ∣_ V = f.resLE V U hUV := by
    have hl : j ≫ (((W0.ι ≫ f) ⁻¹ᵁ V).ι ≫ W0.ι) = U.ι := IsOpenImmersion.lift_fac _ _ _
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι, ← hl]
    simp only [Category.assoc]
  have : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ (((W0.ι ≫ f) ⁻¹ᵁ V).ι ≫ W0.ι)) := by
      rw [IsOpenImmersion.lift_fac]
      infer_instance
    exact IsOpenImmersion.of_comp j (((W0.ι ≫ f) ⁻¹ᵁ V).ι ≫ W0.ι)
  have : Surjective (j ≫ (W0.ι ≫ f) ∣_ V) := by
    rw [hj]
    refine ⟨fun y => ⟨⟨σ y.1, hσU y.1 y.2⟩, ?_⟩⟩
    apply V.ι.isOpenEmbedding.injective
    exact (congrArg (fun φ : U.toScheme ⟶ Y => φ ⟨σ y.1, hσU y.1 y.2⟩)
      (Scheme.Hom.resLE_comp_ι f hUV)).trans (hfσ y.1)
  have : GeometricallyIrreducible (j ≫ (W0.ι ≫ f) ∣_ V) := inferInstance
  rw [← hj]
  exact AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected _

end
