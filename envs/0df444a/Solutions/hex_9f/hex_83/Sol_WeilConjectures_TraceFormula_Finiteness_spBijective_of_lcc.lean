-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.spBijective_of_lcc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:14.138095+00:00
-- url     : https://prove2.me/submissions/f5fc7949-5a6c-425c-bb3f-a228da1cefea

import Mathlib
import Definitions.hex_63.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessDevissageSp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.spBijective_of_lcc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {S X' : Scheme.{u}} (f : X' ⟶ S) [AlgebraicGeometry.Etale f]
  {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s' : Spec (.of Ω) ⟶ X'} {t' : Spec (.of Ω') ⟶ X'}
  (α : Scheme.pointSmallEtale (t' ≫ f) ⟶ Scheme.pointSmallEtale (s' ≫ f))

variable {f α}

variable (hα : (α.hom.app (Scheme.Etale.mk f) (ptX f)).left = t')

/-- Specialization maps of finite locally constant sheaves are bijective -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf S) (hF : IsFiniteLocallyConstant F) :
    SpBijective F := by
  intro Ω Ω' _ _ _ _ s t α
  obtain ⟨X', f, hf, A, hA, s', hs', ⟨e⟩⟩ := exists_lift_trivial F hF s
  subst hs'
  obtain ⟨t', ht, hα⟩ : ∃ t' : Spec (.of Ω') ⟶ X', t' ≫ f = t ∧
      (α.hom.app (Scheme.Etale.mk f) (ptX f)).left = t' :=
    ⟨_, Over.w (α.hom.app (Scheme.Etale.mk f) (ptX f)), rfl⟩
  subst ht
  let β := liftPtHom (f := f) (α := α) hα

  have hc : IsIso (sp β ((constantSheaf (smallEtaleSiteTopology X') Ab.{u + 1}).obj A)) := by
    have h1 : IsIso (constGerm s' A) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_constGerm s' A)
    have h2 : IsIso (constGerm t' A) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_constGerm t' A)
    have hcomp : constGerm s' A ≫ sp β _ = constGerm t' A := by
      unfold constGerm
      rw [Category.assoc]
      erw [sp_germ]
      congr 2
      exact Subsingleton.elim _ _
    have : sp β ((constantSheaf (smallEtaleSiteTopology X') Ab.{u + 1}).obj A) =
        inv (constGerm s' A) ≫ constGerm t' A := by
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  have hn := (GrothendieckTopology.Point.Hom.sheafFiber (A := Ab.{u + 1}) β).naturality e.hom
  have hb : IsIso (sp β ((smallEtalePullback f).obj F)) := by
    have : sp β ((smallEtalePullback f).obj F) =
        (Scheme.pointSmallEtale s').sheafFiber.map e.hom ≫
          sp β ((constantSheaf (smallEtaleSiteTopology X') Ab.{u + 1}).obj A) ≫
            (Scheme.pointSmallEtale t').sheafFiber.map e.inv := by
      rw [← Category.assoc]
      erw [hn]
      rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [this]
    infer_instance
  have hsp := sp_liftPtHom hα F
  have : sp α F = (sheafFiberPullbackIso f s').hom.app F ≫ sp β ((smallEtalePullback f).obj F) ≫
      (sheafFiberPullbackIso f t').inv.app F := by
    rw [← Category.assoc, hsp, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have : IsIso (sp α F) := by rw [this]; infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

section Four

variable {A B C D A' B' C' D' : Type*}
  [AddCommGroup A]
  [AddCommGroup B]
  [AddCommGroup C]
  [AddCommGroup D]
  [AddCommGroup A']
  [AddCommGroup B']
  [AddCommGroup C']
  [AddCommGroup D']
  {c : C →+ D}

end Four

section SheafFour

variable {Ω Ω' : Type u}
  [Field Ω]
  [IsSepClosed Ω]
  [Field Ω']
  [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S}
  {t : Spec (.of Ω') ⟶ S}
  (β : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
  {A B C D : SmallEtaleAbelianSheaf S}
  {c : C ⟶ D}

end SheafFour

end WeilConjectures.TraceFormula.Finiteness
end

end
