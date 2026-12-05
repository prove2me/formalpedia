-- Prove2me | solution 1 for WeilConjectures.Etale.sheafFiber_surjective_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:38.71882+00:00
-- url     : https://prove2.me/submissions/b3921138-6265-4349-b88f-e5d8a759c468

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sheafFiber_surjective_of_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

/-- Surjectivity on stalks of a map to a constant sheaf, after pullback -/
theorem _root_.solution {Y Y' : Scheme.{0}} (v : Y' ⟶ Y)
    {X : SmallEtaleAbelianSheaf Y} {X' : SmallEtaleAbelianSheaf Y'} (A : Ab.{1}) (φ : X ⟶ const Y A)
    (ψ : X' ⟶ const Y' A) (α : X' ≅ (smallEtalePullback v).obj X)
    (h : ψ = α.hom ≫ (smallEtalePullback v).map φ ≫ (constIso v A).hom)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y')
    (hs : Function.Surjective ((Scheme.pointSmallEtale (s ≫ v)).sheafFiber.map φ)) :
    Function.Surjective ((Scheme.pointSmallEtale s).sheafFiber.map ψ) := by
  have surj_iso : ∀ {B C : Ab.{1}} (e : B ≅ C), Function.Surjective e.hom :=
    fun e y => ⟨e.inv y, Iso.inv_hom_id_apply e y⟩
  have surj_comp : ∀ {B C D : Ab.{1}} (f : B ⟶ C) (g : C ⟶ D), Function.Surjective f →
      Function.Surjective g → Function.Surjective (f ≫ g) := by
    intro B C D f g hf hg y
    obtain ⟨z, rfl⟩ := hg y
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨x, rfl⟩
  have nat := (sheafFiberPullbackIso v s).hom.naturality φ
  simp only [Functor.comp_map] at nat
  have hv : (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePullback v).map φ) =
      (sheafFiberPullbackIso v s).inv.app X ≫ (Scheme.pointSmallEtale (s ≫ v)).sheafFiber.map φ ≫
        (sheafFiberPullbackIso v s).hom.app (const Y A) := by
    rw [nat, Iso.inv_hom_id_app_assoc]
  rw [h, Functor.map_comp, Functor.map_comp, hv]
  refine surj_comp _ _ (surj_iso ((Scheme.pointSmallEtale s).sheafFiber.mapIso α)) ?_
  refine surj_comp _ _ ?_ (surj_iso ((Scheme.pointSmallEtale s).sheafFiber.mapIso (constIso v A)))
  refine surj_comp _ _ (surj_iso ((sheafFiberPullbackIso v s).app X).symm) ?_
  exact surj_comp _ _ hs (surj_iso ((sheafFiberPullbackIso v s).app (const Y A)))

end
