-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.shriekLocProp_elemFib
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:16:17.895182+00:00
-- url     : https://prove2.me/submissions/8ca0d793-1028-471b-9f88-14e457aca247

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc
import Theorems.hex_d5.hex_0b.Thm_WeilConjectures_Etale_RfShriek_isTorsionSheaf_shriek
import Theorems.hex_3f.hex_c7.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_pLoc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.shriekLocProp_elemFib`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

/-- Elementary fibrations satisfy étale locality -/
theorem _root_.solution (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B)
    (hred : ∀ ⦃T : Scheme.{0}⦄ (τ : T ⟶ Spec (.of B)) [Etale τ], IsReduced T) :
    ShriekLocProp D.f := by
  intro T τ _ _ _ W j _ q
  have := hred τ
  obtain ⟨c, hc⟩ := exists_pLoc K D τ q
  let iso : shriek (locJ j D.f τ) ⋙ shriek (pullback.fst D.f τ) ≅
      shriek (locπ j D.f τ) ⋙ shriek j :=
    (shriekCompIso _ _).symm ≪≫ FinPush.shriekIsoOfEq' pullback.condition.symm ≪≫
      shriekCompIso _ _
  refine ⟨(Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (shriek (locJ j D.f τ)) c ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight iso.hom (higherDirectImage D.f q) ≫
    (Functor.associator _ _ _).hom, fun G hG ↦ ?_⟩
  have h1 : IsIso (c.app ((shriek (locJ j D.f τ)).obj G)) :=
    hc _ (RfShriek.isTorsionSheaf_shriek _ hG)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp, Category.comp_id]
  exact IsIso.comp_isIso' h1 inferInstance

end WeilConjectures.PoincareDuality.FundSucc
end

end
