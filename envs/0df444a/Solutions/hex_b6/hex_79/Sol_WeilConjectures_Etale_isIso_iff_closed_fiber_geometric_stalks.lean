-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_iff_closed_fiber_geometric_stalks
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:59.72507+00:00
-- url     : https://prove2.me/submissions/f566cd9e-a9ee-427c-ae93-0f4213aa2a93

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_iff_closed_fiber_geometric_stalks`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u v w

namespace WeilConjectures.Etale

private abbrev closedFiberIndex {T S : Scheme.{u}} (f : T ⟶ S) :=
  {x : T // IsClosed ({f.asFiber x} : Set (f.fiber (f x)))}

private def closedFiberPoints {T S : Scheme.{u}} (f : T ⟶ S) :
    ObjectProperty (smallEtaleSiteTopology T).Point.{u + 1} :=
  ObjectProperty.ofObj (fun x : closedFiberIndex f ↦
    Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (geomPt T x.1)))

private theorem geom_point_at_base (T : Scheme.{u}) (x : T) : geomPt T x default = x := by
  simp [geomPt, Scheme.SpecToEquivOfField]

private theorem open_eq_univ_of_closed_points {Z : Type u}
    [hZ : TopologicalSpace Z] [hJ : JacobsonSpace Z]
    (W : Set Z) (hW : IsOpen W) (hc : closedPoints Z ⊆ W) : W = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨y, hy, hyc⟩ :=
    nonempty_inter_closedPoints (Z := Wᶜ) ⟨x, hx⟩ hW.isClosed_compl.isLocallyClosed
  exact hy (hc hyc)

private theorem asFiber_closed_of_fiber_closed {T S : Scheme.{u}} (f : T ⟶ S)
    (x : T) (y : S) (z : f.fiber y) (hz : IsClosed ({z} : Set (f.fiber y)))
    (hzx : f.fiberι y z = x) :
    IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
  have hxy : f x = y := by
    rw [← hzx]
    have h := (f.fiberHomeo y z).2
    simpa only [Scheme.Hom.fiberHomeo_apply, Set.mem_preimage, Set.mem_singleton_iff] using h
  subst y
  have heq : z = f.asFiber x := by
    apply (f.fiberι (f x)).isEmbedding.injective
    simpa only [Scheme.Hom.fiberι_asFiber] using hzx
  simpa only [← heq] using hz

set_option backward.isDefEq.respectTransparency.types false in

private theorem closed_fiber_image_of_closed
    {X T S : Scheme.{u}} (a : X ⟶ T) [ha : LocallyOfFiniteType a]
    (f : T ⟶ S) [hf : LocallyOfFiniteType f] (y : S)
    (z : (a ≫ f).fiber y)
    (hz : IsClosed ({z} : Set ((a ≫ f).fiber y))) :
    IsClosed ({f.asFiber (a ((a ≫ f).fiberι y z))} :
      Set (f.fiber (f (a ((a ≫ f).fiberι y z))))) := by
  let e := pullbackRightPullbackFstIso f (S.fromSpecResidueField y) a
  let q : (a ≫ f).fiber y ⟶ f.fiber y :=
    e.inv ≫ pullback.snd a (f.fiberι y)
  letI baseFiniteType : LocallyOfFiniteType (pullback.snd a (f.fiberι y)) :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) a (f.fiberι y) ha
  letI fiberFiniteType : LocallyOfFiniteType q :=
    MorphismProperty.comp_mem (W := @LocallyOfFiniteType) _ _
      (MorphismProperty.of_isIso @LocallyOfFiniteType e.inv) baseFiniteType
  have hz' : IsClosed ({q z} : Set (f.fiber y)) :=
    q.closePoints_subset_preimage_closedPoints hz
  have hq : q ≫ f.fiberι y = (a ≫ f).fiberι y ≫ a := by
    dsimp only [q, e, Scheme.Hom.fiberι, Scheme.Hom.fiber]
    exact pullbackRightPullbackFstIso_inv_snd_fst f (S.fromSpecResidueField y) a
  have hpoint : f.fiberι y (q z) = a ((a ≫ f).fiberι y z) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun k : (a ≫ f).fiber y ⟶ T => k z) hq
  exact asFiber_closed_of_fiber_closed f _ y (q z) hz' hpoint

private theorem closed_fiber_points_conservative {T S : Scheme.{u}}
    (f : T ⟶ S) [hf : LocallyOfFiniteType f] :
    (closedFiberPoints f).IsConservativeFamilyOfPoints := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro V R hR
  obtain ⟨α, U, p, rfl⟩ := R.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro x
  let g : V.left ⟶ S := V.hom ≫ f
  letI compositeFiniteType : LocallyOfFiniteType g := by
    dsimp only [g]
    infer_instance
  let y : S := g x
  let W : Set (g.fiber y) :=
    (g.fiberι y) ⁻¹' (⋃ a, Set.range (p a).left)
  have hWopen : IsOpen W := by
    apply IsOpen.preimage (g.fiberι y).continuous
    exact isOpen_iUnion fun a => (p a).left.isOpenMap.isOpen_range
  have hWclosed : closedPoints (g.fiber y) ⊆ W := by
    intro z hz
    let t : T := V.hom (g.fiberι y z)
    have ht : IsClosed ({f.asFiber t} : Set (f.fiber (f t))) := by
      exact closed_fiber_image_of_closed V.hom f y z hz
    let i : closedFiberIndex f := ⟨t, ht⟩
    have hi : geomPt T i.1 default = V.hom (g.fiberι y z) := by
      exact geom_point_at_base T t
    obtain ⟨z', hz'⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective
      (geomPt T i.1) hi V ⟨g.fiberι y z, rfl⟩
    rw [Subtype.ext_iff] at hz'
    simp only [Functor.id_obj, Scheme.pointSmallEtaleFiberObjToPreimage_coe,
      Scheme.Etale.forget_obj_left] at hz'
    change g.fiberι y z ∈ ⋃ a, Set.range (p a).left
    rw [← hz']
    obtain ⟨A, h, ⟨B, k, _, ⟨j⟩, rfl⟩, ⟨v⟩, hv⟩ := hR ⟨_, ⟨i⟩⟩ (ULift.up z')
    have hv' := congrArg ULift.down hv
    subst hv'
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨j, (Scheme.pointSmallEtaleFiberObjToPreimage (geomPt T i.1) hi
      (v ≫ k.hom)).1, rfl⟩
  have hWall : W = Set.univ := open_eq_univ_of_closed_points W hWopen hWclosed
  have hx : g.asFiber x ∈ W := by rw [hWall]; trivial
  change g.fiberι y (g.asFiber x) ∈ ⋃ a, Set.range (p a).left at hx
  simpa only [y, Scheme.Hom.fiberι_asFiber] using hx

private theorem isIso_map_iff_natIso {C : Type v} {D : Type w} [hC : Category C] [hD : Category D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (g : A ⟶ B) :
    IsIso (F.map g) ↔ IsIso (G.map g) := by
  constructor <;> intro h
  · rw [← NatIso.naturality_1 e g]; infer_instance
  · rw [← NatIso.naturality_2 e g]; infer_instance

theorem _root_.solution
    {T S : Scheme.{u}} (f : T ⟶ S) [hf : LocallyOfFiniteType f]
    {F G : SmallEtaleAbelianSheaf T} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ (Ω : Type u) [hΩ : Field Ω] [hsep : IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ T),
      IsClosed ({f.asFiber (s default)} : Set (f.fiber (f (s default)))) →
        IsIso (((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u + 1})).map φ) := by
  constructor
  · intro hiso Ω hΩ hsep s hs
    letI isoφ : IsIso φ := hiso
    infer_instance
  · intro h
    apply ((closed_fiber_points_conservative f).jointlyReflectIsomorphisms
      Ab.{u + 1}).isIso_iff φ |>.mpr
    rintro ⟨_, ⟨x⟩⟩
    let pt := Scheme.pointSmallEtale (geomPt T x.1)
    let e : (Point.ulift.{u, u + 1} pt).sheafFiber
        (A := Ab.{u + 1}) ≅ pt.sheafFiber := sheafFiberUliftIso pt
    apply (isIso_map_iff_natIso e φ).2
    apply h (SeparableClosure (T.residueField x.1)) (geomPt T x.1)
    have hClosedAt : ∀ z : T, z = x.1 →
        IsClosed ({f.asFiber z} : Set (f.fiber (f z))) := by
      rintro z rfl
      exact x.2
    exact hClosedAt _ (geom_point_at_base T x.1)

end WeilConjectures.Etale
end

end
