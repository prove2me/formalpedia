-- Prove2me | solution 1 for WeilConjectures.Etale.genTransition_open_counit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:44.959959+00:00
-- url     : https://prove2.me/submissions/31de02ee-1452-484a-a83f-c790ba8c02cc

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genTransition_open_counit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem fk_cancel {C : Type*} [Category C] {A B D E : C} (e₁ : B ≅ A) (e₂ : D ≅ B) (f : A ⟶ E) :
    (e₁.inv ≫ e₂.inv) ≫ e₂.hom ≫ e₁.hom ≫ 𝟙 A ≫ f = f := by
  simp

/-- The open counit read through extension by zero is the transition -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {W W' U : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι]
    (b : W' ⟶ W) [IsOpenImmersion b] :
    (∀ A : Ab.{1}, etaleAug b A = (openCounitConst b).app A) ∧
    (∀ A : Ab.{1}, genTransition ι b A =
      (shriekCompIso b ι).hom.app (const W' A) ≫ (shriek ι).map ((openCounitConst b).app A)) ∧
    (∀ ν : ℕ, genTransition ι b (Lam.{0} ℓ ν) =
      (shriekCompIso b ι).hom.app (const W' (Lam.{0} ℓ ν)) ≫
        (shriek ι).map ((higherDirectImageZeroIso (𝟙 W) ≪≫ smallEtalePushforwardId W).inv.app
            ((shriek b).obj (const W' (Lam.{0} ℓ ν))) ≫ (openCounitLevels ℓ b).app ν)) := by
  have h1 : ∀ A : Ab.{1}, etaleAug b A = (openCounitConst b).app A := by
    intro A
    simp only [etaleAug, openCounitConst, constIso, Iso.trans_inv, Iso.app_inv, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
      Functor.map_comp, Category.id_comp, Category.assoc]
    erw [Category.comp_id]
  have h2 : ∀ A : Ab.{1}, genTransition ι b A =
      (shriekCompIso b ι).hom.app (const W' A) ≫ (shriek ι).map ((openCounitConst b).app A) := by
    intro A
    rw [← h1]
    rfl
  refine ⟨h1, h2, fun ν => ?_⟩
  rw [h2]
  congr 2
  simp only [openCounitLevels, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Category.id_comp, Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  exact (fk_cancel ((smallEtalePushforwardId W).app _) ((higherDirectImageZeroIso (𝟙 W)).app _) _).symm

end WeilConjectures.Etale
end

end
