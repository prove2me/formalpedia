-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.hcMap_transport_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:42.026709+00:00
-- url     : https://prove2.me/submissions/883d8728-8811-4c51-b25a-0794a5ace1d7

import Mathlib
import Definitions.hex_6c.hex_62.Def_WeilConjectures_PoincareDuality_ShriekGenTransport
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.hcMap_transport_of_finite`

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

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section GenNat

variable {U V : Scheme.{0}} (g : V ⟶ U) [AlgebraicGeometry.Etale g] (N : ℕ)

lemma restrCompIso_inv_app_apply {W : Scheme.{0}} (a : W ⟶ V) [AlgebraicGeometry.Etale a]
    (F : SmallEtaleAbelianSheaf U) (T : W.Etale)
    (x : ToType (F.obj.obj (op ((etaleMap g).obj ((etaleMap a).obj T))))) :
    ((restrCompIso a g).inv.app F).hom.app (op T) x =
      F.obj.map ((etaleMapCompIso a g).hom.app T).op x := rfl

lemma genShriekIso_eSec (A : V.Etale) :
    (genShriekIso g N A).hom.hom.app (op ((etaleMap g).obj A)) (eSec ((etaleMap g).obj A) N) =
      ((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N) := by
  have hU : (shriekAdj (A.hom ≫ g)).unit.app (const A.left (zmodAb N)) ≫
      (restr (A.hom ≫ g)).map (genShriekIso g N A).hom =
      (((shriekAdj A.hom).comp (shriekAdj g)).ofNatIsoRight (restrCompIso A.hom g).symm).unit.app
        (const A.left (zmodAb N)) :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  rw [TraceFormula.Glue.unit_ofNatIsoRight_app, Adjunction.comp_unit_app] at hU
  have h1 := congrArg (fun φ ↦ φ.hom.app (op (termObj A.left))
    ((cAdj A).unit.app (zmodAb N) (ULift.up 1))) hU
  change (genShriekIso g N A).hom.hom.app
      (op ((etaleMap ((etaleMap g).obj A).hom).obj (termObj ((etaleMap g).obj A).left)))
      (eSec' ((etaleMap g).obj A) N) =
    ((restrCompIso A.hom g).inv.app ((shriek g).obj (genSheaf A N))).hom.app (op (termObj A.left))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app
        (op ((etaleMap A.hom).obj (termObj A.left))) (eSec' A N)) at h1
  rw [restrCompIso_inv_app_apply] at h1
  have hmor : ((etaleMapCompIso A.hom g).hom.app (termObj A.left)).op ≫
      (isoTop ((etaleMap g).obj A)).inv.op = ((etaleMap g).map (isoTop A).inv).op := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    simp [isoTop, etaleMapCompIso]
    rfl
  rw [eSec, eSec, NatTrans.naturality_apply, h1]
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf A N)).hom]
  change _ = ((shriek g).obj (genSheaf A N)).obj.map ((etaleMap g).map (isoTop A).inv).op
    (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op ((etaleMap A.hom).obj (termObj A.left)))
      (eSec' A N))
  rw [← hmor, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

lemma genHomOf_etaleMap {A B : V.Etale} (m : A ⟶ B) :
    genHomOf N ((etaleMap g).map m) ≫ (genShriekIso g N B).hom =
      (genShriekIso g N A).hom ≫ (shriek g).map (genHomOf N m) := by
  apply hom_ext_eSec
  change (genShriekIso g N B).hom.hom.app _ ((genHomOf N ((etaleMap g).map m)).hom.app _
      (eSec _ N)) = ((shriek g).map (genHomOf N m)).hom.app _
      ((genShriekIso g N A).hom.hom.app _ (eSec _ N))
  rw [genHomOf_app_eSec, NatTrans.naturality_apply, genShriekIso_eSec, genShriekIso_eSec]
  have hu := congrArg (fun φ ↦ φ.hom.app (op A) (eSec A N))
    ((shriekAdj g).unit_naturality (genHomOf N m))
  change ((shriek g).map (genHomOf N m)).hom.app (op ((etaleMap g).obj A))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N)) =
    ((shriekAdj g).unit.app (genSheaf B N)).hom.app (op A)
      ((genHomOf N m).hom.app (op A) (eSec A N)) at hu
  rw [genHomOf_app_eSec] at hu
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf B N)).hom] at hu
  exact hu.symm

end GenNat

section Decomp

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma shriekGenObjHom_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] :
    shriekGenObjHom g h = (etaleMap g).map (overObjHom h) ≫ (termIso g).hom := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id h).symm

theorem exists_shriekGenMap_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ∃ (α : shriekGen ℓ (h ≫ g) ν ≅ (shriek g).obj (genSheaf (overObj h) (ℓ ^ (ν + 1))))
      (β : (shriek g).obj (genSheaf (termObj V₁) (ℓ ^ (ν + 1))) ≅ shriekGen ℓ g ν),
      shriekGenMap ℓ g h ν =
        α.hom ≫ (shriek g).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h)) ≫ β.hom := by
  refine ⟨shriekGenIso ℓ (h ≫ g) ν ≪≫ genShriekIso g _ (overObj h),
    (genShriekIso g _ (termObj V₁)).symm ≪≫ genHomOfIso _ (termIso g) ≪≫
      (shriekGenIso ℓ g ν).symm, ?_⟩
  have key := genHomOf_etaleMap g (ℓ ^ (ν + 1)) (overObjHom h)
  rw [shriekGenMap_eq, shriekGenObjHom_eq, ← genHomOf_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, genHomOfIso]
  rw [← reassoc_of% key, Iso.hom_inv_id_assoc]

end Decomp

section Zero

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

lemma comp_mk₀_comp {Z A B B' : C} {n : ℕ} (x : Ext Z A n) (a : A ⟶ B) (b : B ⟶ B') :
    x.comp (Ext.mk₀ (a ≫ b)) (add_zero n) =
      (x.comp (Ext.mk₀ a) (add_zero n)).comp (Ext.mk₀ b) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma comp_mk₀_eq_zero_iff {Z A A' B B' : C} (α : A ≅ A') (p : A' ⟶ B') (β : B' ≅ B)
    (n : ℕ) :
    (∀ x : Ext Z A n, x.comp (Ext.mk₀ (α.hom ≫ p ≫ β.hom)) (add_zero n) = 0) ↔
      ∀ y : Ext Z A' n, y.comp (Ext.mk₀ p) (add_zero n) = 0 := by
  constructor
  · intro H y
    have h1 := H (y.comp (Ext.mk₀ α.inv) (add_zero n))
    rw [comp_mk₀_comp, comp_mk₀_comp, ← comp_mk₀_comp (a := α.inv), Iso.inv_hom_id,
      Ext.comp_mk₀_id] at h1
    have h2 := congrArg (fun z ↦ z.comp (Ext.mk₀ β.inv) (add_zero n)) h1
    simp only [Ext.zero_comp] at h2
    rwa [← comp_mk₀_comp, Iso.hom_inv_id, Ext.comp_mk₀_id] at h2
  · intro H x
    rw [comp_mk₀_comp, comp_mk₀_comp, H, Ext.zero_comp]

lemma hcMap_eq_zero_iff {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G) (r : ℕ) :
    hcMap i p r = 0 ↔ ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r,
      x.comp (Ext.mk₀ ((shriek (jCompl i)).map p)) (add_zero r) = 0 := by
  rw [AddMonoidHom.ext_iff]
  rfl

end Zero

section Transport

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Vanishing of compactly supported maps transported along a finite map -/
theorem _root_.solution {Xb Zc V V₁ W C D : Scheme.{0}} (i : Zc ⟶ Xb)
    [IsClosedImmersion i] (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j]
    (h₁ : V₁ ⟶ V) [IsOpenImmersion h₁] (iD : D ⟶ C) [IsClosedImmersion iD]
    (e : V₁ ⟶ (openCompl iD).toScheme) [IsIso e] (f : C ⟶ Xb) [IsFinite f]
    (hf : e ≫ jCompl iD ≫ f = h₁ ≫ j ≫ jCompl i) (h : W ⟶ V₁) [AlgebraicGeometry.Etale h]
    (ν r : ℕ) (H : hcMap iD (shriekGenMap ℓ e h ν) r = 0) :
    hcMap i (shriekGenMap ℓ (h₁ ≫ j) h ν) r = 0 := by
  set N := ℓ ^ (ν + 1)
  set c := genHomOf N (overObjHom h)
  have hfa : (h₁ ≫ j) ≫ jCompl i = (e ≫ jCompl iD) ≫ f := by
    simp only [Category.assoc, hf]
  have : AlgebraicGeometry.Etale ((e ≫ jCompl iD) ≫ f) := by rw [← hfa]; infer_instance

  let Ψ : shriek (h₁ ≫ j) ⋙ shriek (jCompl i) ≅
      shriek e ⋙ shriek (jCompl iD) ⋙ smallEtalePushforward f :=
    (shriekCompIso (h₁ ≫ j) (jCompl i)).symm ≪≫ FinPush.shriekIsoOfEq' hfa ≪≫
      TraceFlat.shriekCompFiniteIso (e ≫ jCompl iD) f ≪≫
      Functor.isoWhiskerRight (shriekCompIso e (jCompl iD)) _

  obtain ⟨α, β, hm⟩ := exists_shriekGenMap_eq ℓ (h₁ ≫ j) h ν
  obtain ⟨α', β', hm'⟩ := exists_shriekGenMap_eq ℓ e h ν
  have hX : hcMap i (shriekGenMap ℓ (h₁ ≫ j) h ν) r = 0 ↔
      ∀ x : SmallEtaleCohomology Xb ((smallEtalePushforward f).obj ((shriek (jCompl iD)).obj
        ((shriek e).obj (genSheaf (overObj h) N)))) r,
        x.comp (Ext.mk₀ ((smallEtalePushforward f).map ((shriek (jCompl iD)).map
          ((shriek e).map c)))) (add_zero r) = 0 := by
    rw [hcMap_eq_zero_iff, hm, Functor.map_comp, Functor.map_comp,
      show (shriek (jCompl i)).map α.hom = ((shriek (jCompl i)).mapIso α).hom from rfl,
      show (shriek (jCompl i)).map β.hom = ((shriek (jCompl i)).mapIso β).hom from rfl,
      comp_mk₀_eq_zero_iff]
    have hnat : (shriek (jCompl i)).map ((shriek (h₁ ≫ j)).map c) =
        (Ψ.app _).hom ≫ (smallEtalePushforward f).map ((shriek (jCompl iD)).map
          ((shriek e).map c)) ≫ (Ψ.app _).symm.hom := by
      rw [Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv]
      exact Ψ.hom.naturality c
    rw [hnat, comp_mk₀_eq_zero_iff]
    exact Iff.rfl
  have hC : hcMap iD (shriekGenMap ℓ e h ν) r = 0 ↔
      ∀ y : SmallEtaleCohomology C ((shriek (jCompl iD)).obj
        ((shriek e).obj (genSheaf (overObj h) N))) r,
        y.comp (Ext.mk₀ ((shriek (jCompl iD)).map ((shriek e).map c))) (add_zero r) = 0 := by
    rw [hcMap_eq_zero_iff, hm', Functor.map_comp, Functor.map_comp,
      show (shriek (jCompl iD)).map α'.hom = ((shriek (jCompl iD)).mapIso α').hom from rfl,
      show (shriek (jCompl iD)).map β'.hom = ((shriek (jCompl iD)).mapIso β').hom from rfl,
      comp_mk₀_eq_zero_iff]
  rw [hX]
  intro x
  apply (HFinite_bijective f _ r).1
  rw [map_zero, ← Ext.mapExactFunctor_mk₀, FinPush.HFinite_comp]
  exact hC.mp H _

end Transport

end WeilConjectures.PoincareDuality
end

end
