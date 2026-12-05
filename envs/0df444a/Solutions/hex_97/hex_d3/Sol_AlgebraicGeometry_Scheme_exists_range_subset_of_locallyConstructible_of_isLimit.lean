-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.exists_range_subset_of_locallyConstructible_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:47.210773+00:00
-- url     : https://prove2.me/submissions/7aaea05d-67f3-4e2c-a9bc-09b9ffd5916b

import Mathlib
import Definitions.hex_ec.hex_04.Def_AlgebraicGeometry_Scheme_LimitBaseChange
import Theorems.hex_37.hex_f7.Thm_AlgebraicGeometry_Scheme_exists_eventually_isEmpty_of_isLimit
import Theorems.hex_96.hex_b2.Thm_PrimeSpectrum_exists_range_comap_eq_compl_of_isConstructible

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.exists_range_subset_of_locallyConstructible_of_isLimit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

private theorem exists_affine_complement_piece
    {X : Scheme.{u}} (E : Set X) (hE : Topology.IsLocallyConstructible E)
    (U : Scheme.{u}) [IsAffine U] (m : U ⟶ X) [IsOpenImmersion m] :
    ∃ (T : Scheme.{u}) (f : T ⟶ X), IsAffine T ∧
      Set.range f = Set.range m ∩ Eᶜ := by
  classical
  let e : Spec Γ(U, ⊤) ⟶ X := U.isoSpec.inv ≫ m
  have hlocal : Topology.IsConstructible ((e : Spec Γ(U, ⊤) → X) ⁻¹' E) :=
    (hE.preimage_of_isOpenEmbedding e.isOpenEmbedding).isConstructible
  obtain ⟨R, commR, phi, hphi⟩ :=
    PrimeSpectrum.exists_range_comap_eq_compl_of_isConstructible hlocal
  letI commRingR : CommRing R := commR
  let f : Spec (CommRingCat.of R) ⟶ X := Spec.map (CommRingCat.ofHom phi) ≫ e
  have hrange : Set.range e = Set.range m := by
    change Set.range ((m : U → X) ∘ (U.isoSpec.inv : Spec Γ(U, ⊤) → U)) = Set.range m
    exact U.isoSpec.symm.schemeIsoToHomeo.surjective.range_comp m
  refine ⟨Spec (CommRingCat.of R), f, inferInstance, ?_⟩
  change Set.range ((e : Spec Γ(U, ⊤) → X) ∘ PrimeSpectrum.comap phi) =
    Set.range m ∩ Eᶜ
  erw [Set.range_comp, hphi, ← Set.preimage_compl, Set.image_preimage_eq_inter_range, hrange,
    Set.inter_comm]

private theorem exists_affine_complement_cover
    (X : Scheme.{u}) [CompactSpace X] (E : Set X)
    (hE : Topology.IsLocallyConstructible E) :
    ∃ (T : Scheme.{u}) (f : T ⟶ X), IsAffine T ∧ Set.range f = Eᶜ := by
  classical
  let C := X.affineCover.finiteSubcover
  letI affineChart (j : C.I₀) : IsAffine (C.X j) := by
    dsimp [C]
    infer_instance
  choose T f hT hrange using
    (fun j : C.I₀ => exists_affine_complement_piece E hE (C.X j) (C.f j))
  letI affinePiece (j : C.I₀) : IsAffine (T j) := hT j
  let total : Scheme.{u} := ∐ T
  let totalMap : total ⟶ X := Sigma.desc f
  refine ⟨total, totalMap, inferInstance, ?_⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨j, t⟩, hy⟩ := (AlgebraicGeometry.sigmaMk T).surjective y
    rw [← hy, AlgebraicGeometry.sigmaMk_mk]
    change (Sigma.ι T j ≫ Sigma.desc f) t ∈ Eᶜ
    rw [Sigma.ι_desc]
    exact ((hrange j).le ⟨t, rfl⟩).2
  · intro hx
    have hlocal : x ∈ Set.range (f (C.idx x)) := by
      rw [hrange]
      exact ⟨C.covers x, hx⟩
    obtain ⟨t, ht⟩ := hlocal
    refine ⟨Sigma.ι T (C.idx x) t, ?_⟩
    change (Sigma.ι T (C.idx x) ≫ Sigma.desc f) t = x
    rw [Sigma.ι_desc]
    exact ht

private theorem exists_empty_baseChange_at_stage
    {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    (i : I) {T : Scheme.{u}} (f : T ⟶ D.obj i) [CompactSpace T]
    [IsEmpty ↥(pullback (c.π.app i) f)] :
    ∃ (j : I) (g : j ⟶ i), IsEmpty ↥(pullback (D.map g) f) ∧
      ∀ (k : I) (h : k ⟶ j), IsEmpty ↥(pullback (D.map (h ≫ g)) f) := by
  let F : Over i ⥤ Scheme.{u} :=
    ((Over.post (X := i) D) ⋙ Over.pullback f) ⋙ Over.forget T
  letI connectedIndex : IsConnected (Over i) := IsCofiltered.isConnected (Over i)
  letI transitionAffine {j k : Over i} (h : j ⟶ k) : IsAffineHom (F.map h) := by
    exact MorphismProperty.overPullbackMap (P := @IsAffineHom) f
      ((Over.post (X := i) D).map h)
      (inferInstanceAs (IsAffineHom (D.map h.left)))
  letI compactStage (j : Over i) : CompactSpace (F.obj j) := by
    change CompactSpace ↥(pullback (D.map j.hom) f)
    exact inferInstance
  let cF : Cone F := Scheme.baseChangeLimitCone D c i f
  have hcF : IsLimit cF :=
    isLimitOfPreserves (Over.forget T)
      (isLimitOfPreserves (Over.pullback f) (Over.isLimitConePost i hc))
  haveI limitEmpty : IsEmpty ↥cF.pt := by
    change IsEmpty ↥(pullback (c.π.app i) f)
    infer_instance
  obtain ⟨j, hj, heventual⟩ :=
    Scheme.exists_eventually_isEmpty_of_isLimit F cF hcF
  refine ⟨j.left, j.hom, hj, ?_⟩
  intro k h
  exact heventual (Over.mk (h ≫ j.hom)) (Over.homMk h)

end AlgebraicGeometry.Scheme

/-- A locally constructible set containing the image of the limit contains the image of a stage -/
theorem _root_.solution
    {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) (E : Set (D.obj i)) (hE : Topology.IsLocallyConstructible E)
    (himage : Set.range (c.π.app i) ⊆ E) :
    ∃ (j : I) (g : j ⟶ i), Set.range (D.map g) ⊆ E ∧
      ∀ (k : I) (h : k ⟶ j), Set.range (D.map (h ≫ g)) ⊆ E := by
  classical
  obtain ⟨T, f, hT, hrange⟩ := Scheme.exists_affine_complement_cover (D.obj i) E hE
  letI affineComplement : IsAffine T := hT
  letI emptyAtLimit : IsEmpty ↥(pullback (c.π.app i) f) := by
    apply Scheme.isEmpty_pullback_iff.mpr
    rw [hrange]
    exact Set.disjoint_left.mpr (fun x hx hnot => hnot (himage hx))
  obtain ⟨j, g, hj, hfuture⟩ := Scheme.exists_empty_baseChange_at_stage D c hc i f
  have avoid : ∀ {Y : Scheme.{u}} (a : Y ⟶ D.obj i),
      IsEmpty ↥(pullback a f) → Set.range a ⊆ E := by
    intro Y a ha x hx
    have hd := Scheme.isEmpty_pullback_iff.mp ha
    rw [hrange] at hd
    by_contra hnot
    exact Set.disjoint_left.mp hd hx hnot
  exact ⟨j, g, avoid (D.map g) hj,
    fun k h => avoid (D.map (h ≫ g)) (hfuture k h)⟩
end

end
