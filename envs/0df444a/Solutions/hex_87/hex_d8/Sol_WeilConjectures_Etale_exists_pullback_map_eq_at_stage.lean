-- Prove2me | solution 1 for WeilConjectures.Etale.exists_pullback_map_eq_at_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:08:57.662967+00:00
-- url     : https://prove2.me/submissions/fa7438c6-80b4-400a-935e-c83f5aa6f9a8

import Mathlib
import Definitions.hex_5a.hex_de.Def_WeilConjectures_Etale_GeometricFibrePullback
import Theorems.hex_97.hex_d3.Thm_AlgebraicGeometry_Scheme_exists_range_subset_of_locallyConstructible_of_isLimit
import Theorems.hex_22.hex_12.Thm_WeilConjectures_Etale_stalk_equality_locus_isConstructible

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_pullback_map_eq_at_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem geometricPoint_default (S : Scheme.{0}) (x : S) :
    geomPt S x default = x := by
  simp [geomPt, Scheme.SpecToEquivOfField]

private theorem conservative_canonical_geometricPoints (S : Scheme.{0}) :
    (ObjectProperty.ofObj (fun x : S =>
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt S x)))).IsConservativeFamilyOfPoints := by
  apply CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro X R hR
  obtain ⟨alpha, T, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  let i : S := X.hom x
  have hi : geomPt S i default = X.hom x := geometricPoint_default S i
  obtain ⟨xprime, hxprime⟩ :=
    Scheme.pointSmallEtaleFiberObjToPreimage_surjective (geomPt S i) hi X ⟨x, by simp⟩
  rw [Subtype.ext_iff] at hxprime
  simp only [Functor.id_obj, Scheme.pointSmallEtaleFiberObjToPreimage_coe,
    Scheme.Etale.forget_obj_left] at hxprime
  clear_value i
  subst hxprime
  obtain ⟨W, g, ⟨Z, q, _, ⟨a⟩, rfl⟩, ⟨y⟩, hy⟩ :=
    hR ⟨_, ⟨i⟩⟩ (ULift.up xprime)
  have hyprime := congrArg ULift.down hy
  subst hyprime
  exact ⟨a, (Scheme.pointSmallEtaleFiberObjToPreimage (geomPt S i) hi
    (y ≫ q.hom)).1, rfl⟩

private theorem eq_of_canonical_fiber_eq
    {S : Scheme.{0}} {F G : SmallEtaleAbelianSheaf S} (a b : F ⟶ G)
    (h : ∀ x : S, (sf (Scheme.pointSmallEtale (geomPt S x))).map a =
      (sf (Scheme.pointSmallEtale (geomPt S x))).map b) : a = b := by
  apply ((conservative_canonical_geometricPoints S).jointlyFaithful Ab.{1}).map_injective
  rintro ⟨_, ⟨x⟩⟩
  let e : (Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt S x))).sheafFiber (A := Ab.{1}) ≅
      (Scheme.pointSmallEtale (geomPt S x)).sheafFiber :=
    sheafFiberUliftIso (Scheme.pointSmallEtale (geomPt S x)) (A := Ab.{1})
  rw [← NatIso.naturality_2 e a, ← NatIso.naturality_2 e b, h x]

private theorem canonical_fiber_map_eq_iff
    {X S : Scheme.{0}} (f : X ⟶ S) (x : X)
    {F G : SmallEtaleAbelianSheaf S} (a b : F ⟶ G) :
    (sf (Scheme.pointSmallEtale (geomPt S (f x)))).map a =
      (sf (Scheme.pointSmallEtale (geomPt S (f x)))).map b ↔
    (sf (Scheme.pointSmallEtale (geomPt X x))).map ((smallEtalePullback f).map a) =
      (sf (Scheme.pointSmallEtale (geomPt X x))).map ((smallEtalePullback f).map b) := by
  let e := geometricPointPullbackComparison f x
  constructor
  · intro h
    change (smallEtalePullback f ⋙ sf (Scheme.pointSmallEtale (geomPt X x))).map a =
      (smallEtalePullback f ⋙ sf (Scheme.pointSmallEtale (geomPt X x))).map b
    rw [← NatIso.naturality_1 e a, ← NatIso.naturality_1 e b, h]
  · intro h
    rw [← NatIso.naturality_2 e a, ← NatIso.naturality_2 e b]
    exact congrArg
      (fun k => e.hom.app F ≫ k ≫ e.inv.app G) h

end WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Two maps of constructible sheaves equal on the limit are equal at a stage -/
theorem _root_.solution
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a b : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (heq : (smallEtalePullback (c.π.app i)).map a =
      (smallEtalePullback (c.π.app i)).map b) :
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a =
      (smallEtalePullback (D.map g)).map b := by
  classical
  let E : Set (D.obj i) :=
    {x | (sf (Scheme.pointSmallEtale (geomPt (D.obj i) x))).map a =
      (sf (Scheme.pointSmallEtale (geomPt (D.obj i) x))).map b}
  have hE : Topology.IsConstructible E :=
    WeilConjectures.Etale.stalk_equality_locus_isConstructible a b hF hG
  have himage : Set.range (c.π.app i) ⊆ E := by
    rintro _ ⟨x, rfl⟩
    exact (WeilConjectures.Etale.canonical_fiber_map_eq_iff (c.π.app i) x a b).mpr
      (congrArg (fun k => (sf (Scheme.pointSmallEtale (geomPt c.pt x))).map k) heq)
  obtain ⟨j, g, hstage, hfuture⟩ :=
    Scheme.exists_range_subset_of_locallyConstructible_of_isLimit
      D c hc i E hE.isLocallyConstructible himage
  refine ⟨j, g, WeilConjectures.Etale.eq_of_canonical_fiber_eq _ _ (fun x => ?_)⟩
  exact (WeilConjectures.Etale.canonical_fiber_map_eq_iff (D.map g) x a b).mp
    (hstage ⟨x, rfl⟩)
end

end
