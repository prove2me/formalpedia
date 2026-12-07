-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:24:07.159154+00:00
-- url     : https://prove2.me/submissions/20185186-1e3f-4d24-836e-556be46127ff

import Mathlib
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
import Theorems.hex_5e.hex_6f.Thm_WeilConjectures_Homological_pullFactors_id_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullFactors ι_map_pullQIso)
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso_unit)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedOfNatIso exactPlusSingleNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Homological

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]

local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Derived functor of an exact functor isomorphic to the identity, on single complexes -/
theorem _root_.solution (F : A ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (α : F ≅ 𝟭 A) (n : ℤ) (G : A) :
    (rightDerivedExactNatIso F).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj G) ≫
        (exactPlusSingleNatIso F n).hom.app G ≫ (DerivedCategory.Plus.singleFunctor A n).map (α.hom.app G) =
      (rightDerivedOfNatIso α ≪≫ rightDerivedExactNatIso (𝟭 A) ≪≫ ppId A).hom.app
        ((DerivedCategory.Plus.singleFunctor A n).obj G) := by
  let L : CochainComplex.Plus A := ⟨(HomologicalComplex.single A (.up ℤ) n).obj G, n, inferInstance⟩
  let K := (HomotopyCategory.Plus.quotient A).obj L
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K) :=
    WeilConjectures.TraceFormula.Glue.isIso_rightDerivedFunctorPlusUnit_of_exact F K
  change (rightDerivedExactNatIso F).hom.app (DerivedCategory.Plus.Qh.obj K) ≫ _ ≫ _ =
    (rightDerivedOfNatIso α ≪≫ rightDerivedExactNatIso (𝟭 A) ≪≫ ppId A).hom.app (DerivedCategory.Plus.Qh.obj K)
  rw [← cancel_epi (F.rightDerivedFunctorPlusUnit.app K), reassoc_of% (rightDerivedExactNatIso_unit F K)]
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [reassoc_of% (WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_fac_app α K), reassoc_of% (rightDerivedExactNatIso_unit (𝟭 A) K),
    ← pullFactors_id_hom_app, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  refine (cancel_epi ((pullFactors F).hom.app K)).1 ?_
  erw [Iso.hom_inv_id_app_assoc]
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp]
  have hp : ∀ M : CochainComplex.Plus A, (plusQIso M).hom = 𝟙 _ := fun M => by
    simp [plusQIso, DerivedCategory.quotientCompQhIso, HomologicalComplexUpToQuasiIso.quotientCompQhIso]; rfl
  have hpi : ∀ M : CochainComplex.Plus A, (plusQIso M).inv = 𝟙 _ := fun M => by
    simp [plusQIso, DerivedCategory.quotientCompQhIso, HomologicalComplexUpToQuasiIso.quotientCompQhIso]; rfl
  rw [WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, mapDerivedCategorySingleFunctor_hom_app]
  have hpf : DerivedCategory.Plus.ι.map ((pullFactors F).hom.app K) =
      F.mapDerivedCategoryFactors.hom.app L.obj := by
    have := ι_map_pullQIso F L
    have e1 : F.mapDerivedCategory.map (plusQIso L).hom = 𝟙 _ := by
      rw [hp]; exact F.mapDerivedCategory.map_id _
    rw [e1, hpi] at this
    exact this.trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [hpf, Category.assoc]
  congr 1
  have hq : ∀ X, (DerivedCategory.quotientCompQhIso A).hom.app X = 𝟙 _ := fun X => by
    simp [DerivedCategory.quotientCompQhIso, HomologicalComplexUpToQuasiIso.quotientCompQhIso]; rfl
  have hQ : ∀ {X Y : CochainComplex A ℤ} (φ : X ⟶ Y),
      DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map φ) = DerivedCategory.Q.map φ := by
    intro X Y φ
    have := (DerivedCategory.quotientCompQhIso A).hom.naturality φ
    rw [hq, hq] at this
    exact ((Category.comp_id _).symm.trans this).trans (Category.id_comp _)
  have hL : DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor A n).map (α.hom.app G)) =
      DerivedCategory.Q.map ((HomologicalComplex.single A (.up ℤ) n).map (α.hom.app G)) := hQ _
  let ψ : (F.mapHomologicalComplex (.up ℤ)).obj L.obj ⟶ ((𝟭 A).mapHomologicalComplex (.up ℤ)).obj L.obj :=
    (Functor.mapHomologicalComplexCompIso F.leftUnitor (.up ℤ)).inv.app L.obj ≫
      (Functor.mapHomologicalComplexCompIso (F.leftUnitor ≪≫ α) (.up ℤ)).hom.app L.obj
  have hR : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
      (((Functor.mapHomotopyCategoryPlusCompIso F.leftUnitor).symm ≪≫
        Functor.mapHomotopyCategoryPlusCompIso (F.leftUnitor ≪≫ α)).hom.app K)) = DerivedCategory.Q.map ψ := by
    rw [← hQ]
    rfl
  rw [hL, hR, ← Functor.map_comp]
  congr 1
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  by_cases hi : i = n
  · have hi' := hi.symm
    subst hi'
    simp [ψ, L, HomologicalComplex.singleMapHomologicalComplex, Functor.mapHomologicalComplexCompIso,
      HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
      HomologicalComplex.singleObjXIsoOfEq]
    exact (Category.id_comp _).symm
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n G i hi).eq_of_tgt _ _

end WeilConjectures.Homological
end

end
