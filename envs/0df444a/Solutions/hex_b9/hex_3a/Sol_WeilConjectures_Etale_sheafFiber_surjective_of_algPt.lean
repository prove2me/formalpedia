-- Prove2me | solution 1 for WeilConjectures.Etale.sheafFiber_surjective_of_algPt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:44.298474+00:00
-- url     : https://prove2.me/submissions/65ffb346-6309-4795-9d4d-f9e4127b04b3

import Mathlib
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Theorems.hex_ce.hex_50.Thm_WeilConjectures_HigherDirectImage_Sp_exists_fac_geomPt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sheafFiber_surjective_of_algPt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace RSpt

theorem surj_conj {A A' B B' : AddCommGrpCat.{1}} (α : A ≅ A') (f : A' ⟶ B') (β : B' ≅ B)
    (h : Function.Surjective f) : Function.Surjective (α.hom ≫ f ≫ β.hom) := by
  intro z
  obtain ⟨a, ha⟩ := h (β.inv z)
  refine ⟨α.inv a, ?_⟩
  change β.hom (f (α.hom (α.inv a))) = z
  rw [Iso.inv_hom_id_apply, ha, Iso.inv_hom_id_apply]

end RSpt

open WeilConjectures WeilConjectures.Etale in

/-- Surjectivity on stalks can be checked at the algebraic closure of the residue field -/
theorem _root_.solution {T : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf T} (m : F ⟶ G) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ T)
    (h : Function.Surjective ((Scheme.pointSmallEtale (algPt T (x default))).sheafFiber.map m)) :
    Function.Surjective ((Scheme.pointSmallEtale x).sheafFiber.map m) := by
  let t := x default
  let κ := T.residueField t
  let r : Spec (.of (AlgebraicClosure κ)) ⟶ Spec (.of (SeparableClosure κ)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (SeparableClosure κ) (AlgebraicClosure κ)))
  have hr : r ≫ geomPt T t = algPt T t := by
    have hg : geomPt T t = Spec.map (CommRingCat.ofHom (algebraMap κ (SeparableClosure κ))) ≫
        T.fromSpecResidueField t := rfl
    have ha : algPt T t = Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
        T.fromSpecResidueField t := rfl
    rw [hg, ha, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have h' : Function.Surjective ((Scheme.pointSmallEtale (r ≫ geomPt T t)).sheafFiber.map m) := by
    rw [hr]; exact h
  let E₂ := WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (geomPt T t) r
  have k₂ : (Scheme.pointSmallEtale (geomPt T t)).sheafFiber.map m =
      E₂.hom.app F ≫ (Scheme.pointSmallEtale (r ≫ geomPt T t)).sheafFiber.map m ≫ E₂.inv.app G := by
    rw [← Category.assoc, ← E₂.hom.naturality m, Category.assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  have hg : Function.Surjective ((Scheme.pointSmallEtale (geomPt T t)).sheafFiber.map m) := by
    rw [k₂]; exact RSpt.surj_conj (E₂.app F) _ (E₂.app G).symm h'
  obtain ⟨e, he⟩ := WeilConjectures.HigherDirectImage.Sp.exists_fac_geomPt x (t := t) rfl
  let E₁ := WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (geomPt T t) e
  have k₁ : E₁.inv.app F ≫ (Scheme.pointSmallEtale (geomPt T t)).sheafFiber.map m ≫ E₁.hom.app G =
      (Scheme.pointSmallEtale (e ≫ geomPt T t)).sheafFiber.map m := by
    rw [← Category.assoc, ← E₁.inv.naturality m, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  have he' : Function.Surjective ((Scheme.pointSmallEtale (e ≫ geomPt T t)).sheafFiber.map m) := by
    rw [← k₁]; exact RSpt.surj_conj (E₁.app F).symm _ (E₁.app G) hg
  rw [he] at he'
  exact he'
end

end
