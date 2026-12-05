-- Prove2me | solution 1 for WeilConjectures.Etale.rsl_stage_facts
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:52.052153+00:00
-- url     : https://prove2.me/submissions/c58547f2-1b43-40ad-a3be-d87d63b9d7a1

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.rsl_stage_facts`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.Etale

namespace RSLj

open RSL

variable {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of B))

private instance isAffine_J₀ (i : I₀ s) : IsAffine ((J₀ s).obj i).1.left := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2

private theorem phi_comp {i j : I₀ s} (a : i ⟶ j) :
    ((Rf s).map a.op).hom.comp (WeilConjectures.Etale.RSL.phi s j) = WeilConjectures.Etale.RSL.phi s i := by
  have h : ((J₀ s).map a).1.left ≫ ((J₀ s).obj j).1.hom = ((J₀ s).obj i).1.hom :=
    MorphismProperty.Over.w ((J₀ s).map a).1
  have e : ((J₀ s).obj j).1.hom.appTop ≫ ((J₀ s).map a).1.left.appTop =
      ((J₀ s).obj i).1.hom.appTop :=
    (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop h)
  exact congrArg CommRingCat.Hom.hom
    ((Category.assoc _ _ _).trans (congrArg ((Scheme.ΓSpecIso (.of B)).inv ≫ ·) e))

private theorem phi_etale (i : I₀ s) : (WeilConjectures.Etale.RSL.phi s i).Etale := by
  have hV : AlgebraicGeometry.Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have hA : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj i).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2
  have hB : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of B))).obj ((J₀ s).obj i).1.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have h := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale) ((J₀ s).obj i).1.hom hV
  rw [RSL.phi, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)) h

private theorem spec_psi (i : I₀ s) :
    Spec.map (WeilConjectures.Etale.RSL.psi s i) = sig s ((J₀ s).obj i) ≫ ((J₀ s).obj i).1.left.isoSpec.hom := by
  show Spec.map _ = (Spec.map _ ≫ _) ≫ _
  exact ((Category.comp_id _).symm.trans (congrArg _ (Iso.inv_hom_id _).symm)).trans
    (Category.assoc _ _ _).symm

private theorem spec_phi (i : I₀ s) :
    ((J₀ s).obj i).1.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i)) =
      ((J₀ s).obj i).1.hom := by
  have h1 := Scheme.isoSpec_hom_naturality (X := ((J₀ s).obj i).1.left) (Y := Spec (.of B))
    ((J₀ s).obj i).1.hom
  have h2 : (Spec (.of B)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of B)).inv = 𝟙 _ := by
    rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  calc ((J₀ s).obj i).1.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i))
      = ((J₀ s).obj i).1.left.isoSpec.hom ≫ (Spec.map ((J₀ s).obj i).1.hom.appTop ≫
          Spec.map (Scheme.ΓSpecIso (.of B)).inv) := congrArg _ (Spec.map_comp _ _)
    _ = (((J₀ s).obj i).1.left.isoSpec.hom ≫ Spec.map ((J₀ s).obj i).1.hom.appTop) ≫
          Spec.map (Scheme.ΓSpecIso (.of B)).inv := (Category.assoc _ _ _).symm
    _ = (((J₀ s).obj i).1.hom ≫ (Spec (.of B)).isoSpec.hom) ≫
          Spec.map (Scheme.ΓSpecIso (.of B)).inv := congrArg (· ≫ _) h1
    _ = ((J₀ s).obj i).1.hom ≫ 𝟙 _ := (Category.assoc _ _ _).trans (congrArg _ h2)
    _ = ((J₀ s).obj i).1.hom := Category.comp_id _

private theorem psi_phi (i : I₀ s) :
    ((coc s).ι.app (Opposite.op i)).hom.comp (WeilConjectures.Etale.RSL.phi s i) = algebraMap B (OSh s) := by
  have key : CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i) ≫ WeilConjectures.Etale.RSL.psi s i = Spec.preimage (tc s) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ?_
    refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i))) (spec_psi s i)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (sig s ((J₀ s).obj i) ≫ ·) (spec_phi s i)).trans ?_
    refine (congrArg (· ≫ ((J₀ s).obj i).1.hom) (cD_π_app s i).symm).trans ?_
    exact (htc s i).trans (Spec.map_preimage _).symm
  exact congrArg CommRingCat.Hom.hom key

private theorem etale_transition {i k : I₀ s} (g : k ⟶ i) :
    AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom ((Rf s).map g.op).hom)) := by
  have hk : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s k))) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr (phi_etale s k)
  have hi : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i))) :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr (phi_etale s i)
  have hc : Spec.map (CommRingCat.ofHom ((Rf s).map g.op).hom) ≫
      Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i)) = Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s k)) :=
    (Spec.map_comp _ _).symm.trans (congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r)) (phi_comp s g))
  have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom ((Rf s).map g.op).hom) ≫
      Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i))) := hc ▸ hk
  exact AlgebraicGeometry.Etale.of_comp _ (Spec.map (CommRingCat.ofHom (WeilConjectures.Etale.RSL.phi s i)))

end RSLj

open RSLj in

/-- The ring system of the étale neighbourhoods of a geometric point -/
theorem _root_.solution {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) :
    (∀ {i j : I₀ s} (a : i ⟶ j), ((RSL.Rf s).map a.op).hom.comp (RSL.phi s j) = RSL.phi s i) ∧
    (∀ i : I₀ s, ((RSL.coc s).ι.app (Opposite.op i)).hom.comp (RSL.phi s i) =
      algebraMap B (OSh s)) ∧
    (∀ {i k : I₀ s} (g : k ⟶ i),
      AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom ((RSL.Rf s).map g.op).hom))) :=
  ⟨fun a ↦ phi_comp s a, psi_phi s, fun g ↦ etale_transition s g⟩

end WeilConjectures.Etale
end

end
