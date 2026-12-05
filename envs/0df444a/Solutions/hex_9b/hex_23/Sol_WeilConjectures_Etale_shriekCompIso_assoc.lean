-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCompIso_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:19.756614+00:00
-- url     : https://prove2.me/submissions/b10c180b-ce33-409e-a69b-f83031641d80

import Mathlib
import Definitions.hex_bd.hex_21.Def_WeilConjectures_Etale_ShriekCompIsoAssocDefs
import Theorems.hex_da.hex_e3.Thm_WeilConjectures_Etale_leftAdjointCompIso_shriek
import Theorems.hex_ee.hex_4b.Thm_WeilConjectures_Etale_restrCompIso_assoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCompIso_assoc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

universe u

private theorem lACI_congr {U W Z : Scheme.{u}} (a' : U ⟶ W) (c : W ⟶ Z) [Etale a'] [Etale c]
    {h h' : U ⟶ Z} [Etale h] [Etale h'] (e : h = h') (e' : restr c ⋙ restr a' ≅ restr h) :
    Adjunction.leftAdjointCompIso (shriekAdj a') (shriekAdj c) (shriekAdj h')
        (e' ≪≫ eqToIso (restr_congr_fun e)) =
      Adjunction.leftAdjointCompIso (shriekAdj a') (shriekAdj c) (shriekAdj h) e' ≪≫
        eqToIso (shriek_congr_fun e) := by
  subst e
  simp only [eqToIso_refl, Iso.trans_refl]

/-- Associativity of the composition isomorphisms of extensions by zero -/
theorem _root_.solution {U V W Z : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ Z) [Etale a] [Etale b]
    [Etale c] (F : SmallEtaleAbelianSheaf U) :
    (shriekCompIso a (b ≫ c)).hom.app F ≫ (shriekCompIso b c).hom.app ((shriek a).obj F) =
      eqToHom (by rw [shriek_congr_fun (Category.assoc a b c).symm]) ≫ (shriekCompIso (a ≫ b) c).hom.app F ≫
        (shriek c).map ((shriekCompIso a b).hom.app F) := by
  have hr : Functor.isoWhiskerLeft (restr c) (restrCompIso a b).symm ≪≫
      ((restrCompIso (a ≫ b) c).symm ≪≫ eqToIso (restr_congr_fun (Category.assoc a b c))) =
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (restrCompIso b c).symm (restr a) ≪≫
        (restrCompIso a (b ≫ c)).symm := by
    apply Iso.ext
    apply NatTrans.ext
    funext G
    have h : (restrCompIso a (b ≫ c)).app G ≪≫ (restr a).mapIso ((restrCompIso b c).app G) =
        eqToIso (restr_obj_congr (Category.assoc a b c).symm G) ≪≫ (restrCompIso (a ≫ b) c).app G ≪≫
          (restrCompIso a b).app ((restr c).obj G) := Iso.ext (restrCompIso_assoc a b c G)
    have h' := congrArg Iso.inv h
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, eqToIso.inv, Category.assoc] at h'
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_inv_app, eqToIso.hom, eqToHom_app,
      Category.id_comp]
    exact h'.symm

  have key := Adjunction.leftAdjointCompIso_assoc (shriekAdj a) (shriekAdj b) (shriekAdj c) (shriekAdj (a ≫ b))
    (shriekAdj (b ≫ c)) (shriekAdj (a ≫ (b ≫ c))) (restrCompIso a b).symm (restrCompIso b c).symm
    (restrCompIso a (b ≫ c)).symm ((restrCompIso (a ≫ b) c).symm ≪≫ eqToIso (restr_congr_fun (Category.assoc a b c))) hr
  rw [lACI_congr (a ≫ b) c (Category.assoc a b c), leftAdjointCompIso_shriek, leftAdjointCompIso_shriek, leftAdjointCompIso_shriek,
    leftAdjointCompIso_shriek] at key
  have := congrArg (fun α ↦ α.inv.app F) key
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, eqToIso.inv, Category.comp_id, Category.id_comp, Category.assoc, eqToHom_app] at this
  rw [this]

end WeilConjectures.Etale
end

end
