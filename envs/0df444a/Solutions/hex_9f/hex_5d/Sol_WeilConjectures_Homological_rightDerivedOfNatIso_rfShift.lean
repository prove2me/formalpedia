-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedOfNatIso_rfShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:36.932531+00:00
-- url     : https://prove2.me/submissions/add7d40e-2a17-47b5-a947-55300bb697eb

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat
import Theorems.hex_6b.hex_cc.Thm_WeilConjectures_TraceFormula_Additivity_gammaP_app_quotient
import Theorems.hex_b4.hex_ac.Thm_WeilConjectures_Homological_rfShift_compat_of_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedOfNatIso_rfShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (Fh shiftUnit_app rfShift rfShift_fac gammaP gammaP_app_quotient)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso)

namespace WeilConjectures.Homological

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

open WeilConjectures.Homological (rfShift_compat_of_unit)

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] in

private lemma shc_compIso_inv {F₀ : A ⥤ B} {G₀ : B ⥤ C} {H : A ⥤ C} [F₀.Additive] [G₀.Additive] [H.Additive]
    (e : F₀ ⋙ G₀ ≅ H) : (Functor.mapHomotopyCategoryPlusCompIso e).inv = gammaP F₀ e.inv := by
  apply NatTrans.ext
  funext K
  obtain ⟨M, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  rw [gammaP_app_quotient]
  apply (HomotopyCategory.Plus.ι C).map_injective
  simp [Functor.mapHomotopyCategoryPlusCompIso, Functor.mapHomotopyCategoryCompIso]
  erw [Quotient.natTransLift_app]
  rfl

private instance shc_compIso_inv_commShift {F₀ : A ⥤ B} {G₀ : B ⥤ C} {H : A ⥤ C} [F₀.Additive] [G₀.Additive]
    [H.Additive] (e : F₀ ⋙ G₀ ≅ H) :
    NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).inv ℤ := by
  rw [shc_compIso_inv]; infer_instance

private instance shc_compIso_hom_commShift {F₀ : A ⥤ B} {G₀ : B ⥤ C} {H : A ⥤ C} [F₀.Additive] [G₀.Additive]
    [H.Additive] (e : F₀ ⋙ G₀ ≅ H) :
    NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).hom ℤ := by
  have : NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).symm.hom ℤ :=
    shc_compIso_inv_commShift e
  exact NatTrans.CommShift.of_iso_inv (Functor.mapHomotopyCategoryPlusCompIso e).symm ℤ

/-- The isomorphism of right derived functors induced by a natural isomorphism commutes with the shift step -/
theorem _root_.solution [EnoughInjectives A] {F F' : A ⥤ B} [F.Additive] [F'.Additive]
    (a : F ≅ F') (K : DerivedCategory.Plus A) :
    (rightDerivedOfNatIso a).hom.app (K⟦(1 : ℤ)⟧) ≫ (rfShift F').app K =
      (rfShift F).app K ≫ ((rightDerivedOfNatIso a).hom.app K)⟦(1 : ℤ)⟧' := by
  let h := (Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
    Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)
  have hfac (Y : HomotopyCategory.Plus A) :
      F.rightDerivedFunctorPlusUnit.app Y ≫ (rightDerivedOfNatIso a).hom.app (DerivedCategory.Plus.Qh.obj Y) =
        DerivedCategory.Plus.Qh.map (h.hom.app Y) ≫ F'.rightDerivedFunctorPlusUnit.app Y := by
    simp only [rightDerivedOfNatIso, Functor.rightDerivedNatIso_hom, Functor.rightDerivedNatTrans_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
    rfl
  have : NatTrans.CommShift h.hom ℤ := by
    simp only [h, Iso.trans_hom, Iso.symm_hom]; infer_instance
  have hc (X : HomotopyCategory.Plus A) :
      DerivedCategory.Plus.Qh.map (h.hom.app (X⟦(1 : ℤ)⟧)) ≫ ((Fh F').commShiftIso (1 : ℤ)).hom.app X =
        ((Fh F).commShiftIso (1 : ℤ)).hom.app X ≫ (DerivedCategory.Plus.Qh.map (h.hom.app X))⟦(1 : ℤ)⟧' := by
    have := NatTrans.shift_app_comm (Functor.whiskerRight h.hom DerivedCategory.Plus.Qh) (1 : ℤ) X
    simpa only [Functor.whiskerRight_app] using this.symm
  exact rfShift_compat_of_unit F F'.rightDerivedFunctorPlus (rfShift F') (rightDerivedOfNatIso a).hom (fun X ↦ by
    rw [reassoc_of% (hfac (X⟦(1 : ℤ)⟧)), hfac]
    erw [← reassoc_of% (shiftUnit_app F' X), rfShift_fac]
    rw [reassoc_of% (hc X), Functor.map_comp]) K

end WeilConjectures.Homological
end

end
