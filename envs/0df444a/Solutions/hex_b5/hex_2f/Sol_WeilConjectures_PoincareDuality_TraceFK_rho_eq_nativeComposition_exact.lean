-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rho_eq_nativeComposition_exact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:54:02.412305+00:00
-- url     : https://prove2.me/submissions/2033e57f-06b7-4768-92bd-e6e1d9b78542

import Mathlib
import Theorems.hex_33.hex_8e.Thm_WeilConjectures_PoincareDuality_TraceFK_rho_nativeComposition_unit_on_complex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rho_eq_nativeComposition_exact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
    [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [P.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [P.PreservesInjectiveObjects]

/-- Two derived composition isomorphisms agree -/
theorem _root_.solution
    (e : P ⋙ G ≅ H) (K : DerivedCategory.Plus A) :
    (rho P e.inv).app K =
      (rightDerivedOfNatIso e).inv.app K ≫
        (rightDerivedCompositionNatIso P G).hom.app K ≫
        G.rightDerivedFunctorPlus.map ((rightDerivedExactNatIso P).hom.app K) := by
  let τ₁ : (P ⋙ G).rightDerivedFunctorPlus ⟶ pullPlus P ⋙ G.rightDerivedFunctorPlus :=
    (rightDerivedOfNatIso e).hom ≫ rho P e.inv
  let τ₂ : (P ⋙ G).rightDerivedFunctorPlus ⟶ pullPlus P ⋙ G.rightDerivedFunctorPlus :=
    (rightDerivedCompositionNatIso P G).hom ≫
      Functor.whiskerRight (rightDerivedExactNatIso P).hom G.rightDerivedFunctorPlus
  have ht : τ₁ = τ₂ := by
    apply (P ⋙ G).rightDerivedFunctorPlus.rightDerived_ext
      (P ⋙ G).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A)
    apply NatTrans.ext
    funext J
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective J
    change (P ⋙ G).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedOfNatIso e).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        (rho P e.inv).app (DerivedCategory.Plus.Q.obj L) =
      (P ⋙ G).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedCompositionNatIso P G).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        G.rightDerivedFunctorPlus.map
          ((rightDerivedExactNatIso P).hom.app (DerivedCategory.Plus.Q.obj L))
    exact rho_nativeComposition_unit_on_complex P G H e L
  have hk := NatTrans.congr_app ht K
  change (rightDerivedOfNatIso e).hom.app K ≫ (rho P e.inv).app K =
    (rightDerivedCompositionNatIso P G).hom.app K ≫
      G.rightDerivedFunctorPlus.map ((rightDerivedExactNatIso P).hom.app K) at hk
  calc
    (rho P e.inv).app K = (rightDerivedOfNatIso e).inv.app K ≫
        ((rightDerivedOfNatIso e).hom.app K ≫ (rho P e.inv).app K) := by
      rw [Iso.inv_hom_id_app_assoc]
    _ = _ := by rw [hk]

end WeilConjectures.PoincareDuality.TraceFK
end

end
