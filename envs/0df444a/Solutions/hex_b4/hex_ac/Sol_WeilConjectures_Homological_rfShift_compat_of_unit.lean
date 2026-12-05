-- Prove2me | solution 1 for WeilConjectures.Homological.rfShift_compat_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:51.075427+00:00
-- url     : https://prove2.me/submissions/af7dbf7f-6161-4137-8ad5-313f66479aa6

import Mathlib
import Definitions.hex_ba.hex_15.Def_WeilConjectures_TraceFormula_AdditivityNaturalShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rfShift_compat_of_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory
open WeilConjectures.TraceFormula.Additivity (Fh shiftUnit shiftUnit_app rfShift rfShift_fac_assoc)

namespace WeilConjectures.Homological

/-- Compatibility with the shift step checked on the units of right derived functors -/
theorem _root_.solution {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (Φ : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (σ : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ Φ ⟶ Φ ⋙ shiftFunctor (DerivedCategory.Plus D) (1 : ℤ))
    (τ : F.rightDerivedFunctorPlus ⟶ Φ)
    (h : ∀ X : HomotopyCategory.Plus C,
      F.rightDerivedFunctorPlusUnit.app (X⟦(1 : ℤ)⟧) ≫ τ.app (DerivedCategory.Plus.Qh.obj (X⟦(1 : ℤ)⟧)) ≫
          Φ.map ((DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).hom.app X) ≫
          σ.app (DerivedCategory.Plus.Qh.obj X) =
        ((Fh F).commShiftIso (1 : ℤ)).hom.app X ≫
          (F.rightDerivedFunctorPlusUnit.app X ≫ τ.app (DerivedCategory.Plus.Qh.obj X))⟦(1 : ℤ)⟧')
    (K : DerivedCategory.Plus C) :
    τ.app (K⟦(1 : ℤ)⟧) ≫ σ.app K = (rfShift F).app K ≫ (τ.app K)⟦(1 : ℤ)⟧' := by
  have key : Functor.whiskerLeft (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ)) τ ≫ σ =
      rfShift F ≫ Functor.whiskerRight τ (shiftFunctor (DerivedCategory.Plus D) (1 : ℤ)) := by
    apply (shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙
      F.rightDerivedFunctorPlus).hom_ext_of_isLeftKanExtension (shiftUnit F)
    apply NatTrans.ext
    funext X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [rfShift_fac_assoc, shiftUnit_app, Category.assoc]
    erw [τ.naturality_assoc]
    simpa only [Functor.comp_map, Category.assoc, Functor.map_comp] using h X
  exact NatTrans.congr_app key K

end WeilConjectures.Homological
end

end
