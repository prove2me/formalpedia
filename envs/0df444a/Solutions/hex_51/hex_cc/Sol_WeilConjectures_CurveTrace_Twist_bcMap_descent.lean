-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.bcMap_descent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:21.642039+00:00
-- url     : https://prove2.me/submissions/5c4a31f5-639a-4ee8-8914-7ace9edd3497

import Mathlib
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
import Theorems.hex_27.hex_7e.Thm_WeilConjectures_CurveTrace_Trace_IteratedBaseChange_smallEtalePushforwardComp_assoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Twist.bcMap_descent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
local notation "𝒜" => smallEtalePullbackPushforwardAdjunction
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)

theorem pushforward_assoc_for_mates :
    Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
      smallEtalePushforwardComp f (g ≫ l) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePushforwardComp f g) (smallEtalePushforward l) ≪≫
      smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)) := by
  have h := smallEtalePushforwardComp_assoc f g l
  calc
    _ = (Functor.associator _ _ _).symm ≪≫
        ((Functor.associator _ _ _) ≪≫
          Functor.isoWhiskerLeft (smallEtalePushforward f) (smallEtalePushforwardComp g l) ≪≫
          smallEtalePushforwardComp f (g ≫ l)) := by simp
    _ = _ := by rw [← h]

theorem smallEtalePullbackMate_assoc :
    Functor.isoWhiskerLeft (smallEtalePullback l)
      (Adjunction.leftAdjointCompIso (𝒜 g) (𝒜 f) (𝒜 (f ≫ g))
        (smallEtalePushforwardComp f g)) ≪≫
      Adjunction.leftAdjointCompIso (𝒜 l) (𝒜 (f ≫ g)) (𝒜 (f ≫ g ≫ l))
        (smallEtalePushforwardComp (f ≫ g) l ≪≫
          eqToIso (congrArg smallEtalePushforward (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Adjunction.leftAdjointCompIso (𝒜 l) (𝒜 g) (𝒜 (g ≫ l))
          (smallEtalePushforwardComp g l)) (smallEtalePullback f) ≪≫
      Adjunction.leftAdjointCompIso (𝒜 (g ≫ l)) (𝒜 f) (𝒜 (f ≫ g ≫ l))
        (smallEtalePushforwardComp f (g ≫ l)) :=
  Adjunction.leftAdjointCompIso_assoc (𝒜 l) (𝒜 g) (𝒜 f) (𝒜 (g ≫ l)) (𝒜 (f ≫ g))
    (𝒜 (f ≫ g ≫ l)) (smallEtalePushforwardComp g l) (smallEtalePushforwardComp f g)
    (smallEtalePushforwardComp (f ≫ g) l ≪≫
      eqToIso (congrArg smallEtalePushforward (Category.assoc f g l)))
    (smallEtalePushforwardComp f (g ≫ l)) (pushforward_assoc_for_mates f g l)
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

theorem mateComp_transport {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (e : f ≫ g = h) :
    Adjunction.leftAdjointCompIso (𝒜 g) (𝒜 f) (𝒜 h)
      (smallEtalePushforwardComp f g ≪≫ eqToIso (congrArg smallEtalePushforward e)) =
    (smallEtalePullbackComp f g).symm ≪≫ eqToIso (congrArg smallEtalePullback e) := by
  subst h
  simp only [eqToIso_refl, Iso.trans_refl, smallEtalePullbackComp]
  rfl
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z)

theorem smallEtalePullbackComp_assoc :
    Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫
        eqToIso (congrArg smallEtalePullback (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
      (smallEtalePullbackComp f (g ≫ l)).symm := by
  have h := smallEtalePullbackMate_assoc f g l
  rw [mateComp_transport (f ≫ g) l (f ≫ g ≫ l) (Category.assoc f g l)] at h
  change Functor.isoWhiskerLeft (smallEtalePullback l) (smallEtalePullbackComp f g).symm ≪≫
      ((smallEtalePullbackComp (f ≫ g) l).symm ≪≫
        eqToIso (congrArg smallEtalePullback (Category.assoc f g l))) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackComp g l).symm (smallEtalePullback f) ≪≫
      (smallEtalePullbackComp f (g ≫ l)).symm at h
  exact h
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

section Transport
variable {W X Y : Scheme.{0}}

@[reassoc]
theorem pullComp_inv_eqToHom_left {u v : W ⟶ X} (e : u = v) (c : X ⟶ Y)
    (B : SmallEtaleAbelianSheaf Y) :
    eqToHom (congrArg (fun d => (smallEtalePullback d).obj ((smallEtalePullback c).obj B)) e) ≫
        (smallEtalePullbackComp v c).inv.app B =
      (smallEtalePullbackComp u c).inv.app B ≫
        eqToHom (congrArg (fun d => (smallEtalePullback (d ≫ c)).obj B) e) := by
  subst e
  simp

@[reassoc]
theorem pullComp_hom_eqToHom_left {u v : W ⟶ X} (e : u = v) (c : X ⟶ Y)
    (B : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullbackComp u c).hom.app B ≫
        eqToHom (congrArg (fun d => (smallEtalePullback d).obj ((smallEtalePullback c).obj B)) e) =
      eqToHom (congrArg (fun d => (smallEtalePullback (d ≫ c)).obj B) e) ≫
        (smallEtalePullbackComp v c).hom.app B := by
  subst e
  simp

@[reassoc]
theorem pullComp_inv_eqToHom_right (a : W ⟶ X) {u v : X ⟶ Y} (e : u = v)
    (B : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback a).map (eqToHom (congrArg (fun d => (smallEtalePullback d).obj B) e)) ≫
        (smallEtalePullbackComp a v).inv.app B =
      (smallEtalePullbackComp a u).inv.app B ≫
        eqToHom (congrArg (fun d => (smallEtalePullback (a ≫ d)).obj B) e) := by
  subst e
  simp

@[reassoc]
theorem pullComp_hom_eqToHom_right (a : W ⟶ X) {u v : X ⟶ Y} (e : u = v)
    (B : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullbackComp a u).hom.app B ≫
        (smallEtalePullback a).map (eqToHom (congrArg (fun d => (smallEtalePullback d).obj B) e)) =
      eqToHom (congrArg (fun d => (smallEtalePullback (a ≫ d)).obj B) e) ≫
        (smallEtalePullbackComp a v).hom.app B := by
  subst e
  simp

@[reassoc]
theorem pull_map_eqToHom {u v : W ⟶ X} (e : u = v) {B B' : SmallEtaleAbelianSheaf X} (x : B ⟶ B') :
    (smallEtalePullback u).map x ≫ eqToHom (congrArg (fun d => (smallEtalePullback d).obj B') e) =
      eqToHom (congrArg (fun d => (smallEtalePullback d).obj B) e) ≫ (smallEtalePullback v).map x := by
  subst e
  simp

end Transport

@[reassoc]
theorem pullComp_assoc_app {V W X Y : Scheme.{0}} (a : V ⟶ W) (b : W ⟶ X) (l : X ⟶ Y)
    (B : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullbackComp a b).inv.app ((smallEtalePullback l).obj B) ≫
        (smallEtalePullbackComp (a ≫ b) l).inv.app B ≫
          eqToHom (congrArg (fun c => (smallEtalePullback c).obj B) (Category.assoc a b l)) =
      (smallEtalePullback a).map ((smallEtalePullbackComp b l).inv.app B) ≫
        (smallEtalePullbackComp a (b ≫ l)).inv.app B := by
  have h := congrArg (fun e => e.hom.app B)
    (Trace.IteratedBaseChange.smallEtalePullbackComp_assoc a b l)
  simpa [eqToHom_app] using h

theorem pullComp_map_inv {V W X Y : Scheme.{0}} (a : V ⟶ W) (b : W ⟶ X) (l : X ⟶ Y)
    (B : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback a).map ((smallEtalePullbackComp b l).inv.app B) =
      (smallEtalePullbackComp a b).inv.app ((smallEtalePullback l).obj B) ≫
        (smallEtalePullbackComp (a ≫ b) l).inv.app B ≫
          eqToHom (congrArg (fun c => (smallEtalePullback c).obj B) (Category.assoc a b l)) ≫
            (smallEtalePullbackComp a (b ≫ l)).hom.app B := by
  rw [pullComp_assoc_app_assoc, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

theorem pullComp_map_hom {V W X Y : Scheme.{0}} (a : V ⟶ W) (b : W ⟶ X) (l : X ⟶ Y)
    (B : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback a).map ((smallEtalePullbackComp b l).hom.app B) =
      (smallEtalePullbackComp a (b ≫ l)).inv.app B ≫
        eqToHom (congrArg (fun c => (smallEtalePullback c).obj B) (Category.assoc a b l).symm) ≫
          (smallEtalePullbackComp (a ≫ b) l).hom.app B ≫
            (smallEtalePullbackComp a b).hom.app ((smallEtalePullback l).obj B) := by
  rw [← cancel_epi ((smallEtalePullback a).map ((smallEtalePullbackComp b l).inv.app B)),
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    pullComp_map_inv]
  simp

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {π : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (H : IsPullback g' f' f π) (σ : X' ⟶ X') (F : Y' ⟶ Y') (H' : IsPullback F f' f' σ)
  (hσ : σ ≫ π = π) (hF : F ≫ g' = g')

theorem desc_coherence (B : SmallEtaleAbelianSheaf X) :
    (smallEtalePullbackComp f' σ).inv.app ((smallEtalePullback π).obj B) ≫
        eqToHom (congrArg (fun c => (smallEtalePullback c).obj ((smallEtalePullback π).obj B))
          H'.w.symm) ≫
        (smallEtalePullbackComp F f').hom.app ((smallEtalePullback π).obj B) ≫
        (smallEtalePullback F).map ((smallEtalePullbackComp f' π).inv.app B ≫
          eqToHom (congrArg (fun c => (smallEtalePullback c).obj B) H.w.symm) ≫
          (smallEtalePullbackComp g' f).hom.app B) ≫
        (PullbackCoh.descIso g' F hF).hom.app ((smallEtalePullback f).obj B) =
      (smallEtalePullback f').map ((PullbackCoh.descIso π σ hσ).hom.app B) ≫
        (smallEtalePullbackComp f' π).inv.app B ≫
        eqToHom (congrArg (fun c => (smallEtalePullback c).obj B) H.w.symm) ≫
        (smallEtalePullbackComp g' f).hom.app B := by
  simp only [PullbackCoh.descIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [pullComp_map_inv F f' π B, pullComp_map_hom F g' f B]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [pullComp_inv_eqToHom_left_assoc H'.w.symm π B,
    pullComp_hom_eqToHom_right_assoc F H.w.symm B]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [pullComp_hom_eqToHom_left hF f B]
  rw [pullComp_inv_eqToHom_right_assoc f' hσ B, ← pullComp_assoc_app_assoc f' σ π B]
  simp only [eqToHom_trans_assoc]

/-- The base change map commutes with self-maps over the base -/
theorem _root_.solution (A : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback σ).map ((bcMap H).app A) ≫ (bcMap H').app ((smallEtalePullback g').obj A) ≫
        (smallEtalePushforward f').map ((PullbackCoh.descIso g' F hF).hom.app A) =
      (PullbackCoh.descIso π σ hσ).hom.app ((smallEtalePushforward f).obj A) ≫ (bcMap H).app A := by
  have eH : (smallEtalePullback f').map ((bcMap H).app A) ≫ (𝒜 f').counit.app _ =
      (smallEtalePullbackComp f' π).inv.app _ ≫
        eqToHom (congrArg (fun c => (smallEtalePullback c).obj ((smallEtalePushforward f).obj A))
          H.w.symm) ≫
        (smallEtalePullbackComp g' f).hom.app _ ≫ (smallEtalePullback g').map ((𝒜 f).counit.app A) := by
    rw [← cancel_epi ((smallEtalePullbackComp f' π).hom.app _), Iso.hom_inv_id_app_assoc]
    exact (WeilConjectures.HigherDirectImage.Res.bc_counit H A).symm
  have eH' : (smallEtalePullback f').map ((bcMap H').app ((smallEtalePullback g').obj A)) ≫
      (𝒜 f').counit.app _ =
      (smallEtalePullbackComp f' σ).inv.app _ ≫
        eqToHom (congrArg (fun c => (smallEtalePullback c).obj
          ((smallEtalePushforward f').obj ((smallEtalePullback g').obj A))) H'.w.symm) ≫
        (smallEtalePullbackComp F f').hom.app _ ≫
          (smallEtalePullback F).map ((𝒜 f').counit.app ((smallEtalePullback g').obj A)) := by
    rw [← cancel_epi ((smallEtalePullbackComp f' σ).hom.app _), Iso.hom_inv_id_app_assoc]
    exact (WeilConjectures.HigherDirectImage.Res.bc_counit H' ((smallEtalePullback g').obj A)).symm
  apply ((𝒜 f').homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality]
  rw [reassoc_of% eH', eH]
  have n1 := (smallEtalePullbackComp f' σ).inv.naturality ((bcMap H).app A)
  have n3 := (smallEtalePullbackComp F f').hom.naturality ((bcMap H).app A)
  have n5 := (PullbackCoh.descIso g' F hF).hom.naturality ((𝒜 f).counit.app A)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at n1 n3 n5
  rw [reassoc_of% n1, pull_map_eqToHom_assoc H'.w.symm, reassoc_of% n3,
    ← CategoryTheory.Functor.map_comp_assoc (smallEtalePullback F), eH]
  have hc := desc_coherence H σ F H' hσ hF ((smallEtalePushforward f).obj A)
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hc ⊢
  rw [n5, reassoc_of% hc]

end WeilConjectures.CurveTrace.Twist
end

end
