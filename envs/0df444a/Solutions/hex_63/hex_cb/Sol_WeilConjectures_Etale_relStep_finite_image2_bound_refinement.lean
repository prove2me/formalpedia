-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_finite_image2_bound_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:37.176858+00:00
-- url     : https://prove2.me/submissions/4600f992-3590-4002-9c3b-b9cd2b639880

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_finite_image2_bound_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

private theorem bound_of_etale_refinement (ℓ : ℕ) [Fact ℓ.Prime]
    {X W U V S : Scheme.{0}} (a : W ⟶ X) [IsOpenImmersion a] (p : X ⟶ S)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ S)
    {Y : Scheme.{0}} (J : U ⟶ W) [Etale J] (h : V ⟶ U) [Etale h]
    (r : Y ⟶ V) [Etale r] (ν : ℕ) :
    let T := RfShriek.higher a p 2 ⋙ (Scheme.pointSmallEtale t).sheafFiber (A := Ab.{1})
    let m := T.map (shriekGenMap ℓ J h ν)
    let m' := T.map (shriekGenMap ℓ J (r ≫ h) ν)
    Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) →
      Finite (Set.range m') ∧ Nat.card (Set.range m') ≤ ℓ ^ (ν + 1) := by
  intro T m m' H
  have hsub : Set.range m' ⊆ Set.range m := by
    rintro _ ⟨y, rfl⟩
    refine ⟨T.map (shriekGenMap ℓ (h ≫ J) r ν) (T.map (reassocMap ℓ J h r ν) y), ?_⟩
    dsimp only [m, m']
    rw [shriekGenMap_comp_eq, Functor.map_comp, Functor.map_comp]
    simp only [ConcreteCategory.comp_apply]
  let : Finite (Set.range m) := H.1
  have hfin : (Set.range m).Finite := Set.toFinite _
  exact ⟨(hfin.subset hsub).to_subtype, (Nat.card_mono hfin hsub).trans H.2⟩

theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (ν : ℕ) (x : Spec (OSh s))
    (l : I₀ s) (iP : bcP D (algebraMap B (OSh s)) ⟶ bcP D (RSL.phi s l))
    (iW : bcW D e (algebraMap B (OSh s)) ⟶ bcW D e (RSL.phi s l))
    (iW₀ : bcW₀ D e j₀ (algebraMap B (OSh s)) ⟶ bcW₀ D e j₀ (RSL.phi s l))
    (_hP : IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s)))))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (Spec.map (RSL.psi s l)))
    (_hJ : IsPullback iW (bcE D e (algebraMap B (OSh s))) (bcE D e (RSL.phi s l)) iP)
    (_hI : IsPullback iW₀ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (bcJ₀ D e j₀ (RSL.phi s l)) iW)
    {V : Scheme.{0}} (vJ : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) [Etale vJ]
    (Ht : (Finite (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) ν)))) ∧
      Nat.card (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) ν)))) ≤ ℓ ^ (ν + 1))) :
    ∀ {Z : Scheme.{0}} (k : Z ⟶ pullback vJ iW₀) [Etale k],
      Finite (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (k ≫ pullback.snd vJ iW₀) ν)))) ∧
      Nat.card (Set.range ((Scheme.pointSmallEtale (algPt (Spec (OSh s)) x)).sheafFiber.map
        ((bcHigher D e (algebraMap B (OSh s)) 2).map
          (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (k ≫ pullback.snd vJ iW₀) ν)))) ≤ ℓ ^ (ν + 1) := by
  intro Z k _
  exact bound_of_etale_refinement ℓ (bcE D e (algebraMap B (OSh s)))
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom (algebraMap B (OSh s))))) (algPt (Spec (OSh s)) x) (bcJ₀ D e j₀ (algebraMap B (OSh s))) (pullback.snd vJ iW₀) k ν Ht

end WeilConjectures.Etale
end

end
