-- Prove2me | solution 1 for WeilConjectures.Etale.openShriekUnit_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:48.357803+00:00
-- url     : https://prove2.me/submissions/9c64215f-200e-48f9-acf8-6b59274cadd8

import Mathlib
import Definitions.hex_9c.hex_fa.Def_WeilConjectures_Etale_OpenShriekUnitCompDefs
import Theorems.hex_15.hex_e4.Thm_WeilConjectures_Etale_derivedCompIso_Q
import Theorems.hex_72.hex_b9.Thm_WeilConjectures_Etale_iota_map_pullPlusShriekComp
import Theorems.hex_8c.hex_a3.Thm_WeilConjectures_Homological_exactDerivedAdjunction_unit_Q

attribute [local instance] WeilConjectures.Etale.l2ruShriekLimits WeilConjectures.Etale.sq1dShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openShriekUnit_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso derivedNatIso_Q)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
open private WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction from Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj
open WeilConjectures.Homological

namespace WeilConjectures.Etale.L2ru

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B} {L₃ : A ⥤ C} {R₃ : C ⥤ A}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [L₃.Additive] [R₃.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂] [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits L₃] [PreservesFiniteColimits L₃] [PreservesFiniteLimits R₃] [PreservesFiniteColimits R₃]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃) (α : L₃ ≅ L₁ ⋙ L₂) (β : R₃ ≅ R₂ ⋙ R₁)

private theorem unit_comp_Q
    (h : ∀ X, a₃.unit.app X ≫ R₃.map (α.hom.app X) =
      a₁.unit.app X ≫ R₁.map (a₂.unit.app (L₁.obj X)) ≫ β.inv.app (L₂.obj (L₁.obj X)))
    (K : CochainComplex A ℤ) :
    (exactDerivedAdjunction a₃).unit.app (DerivedCategory.Q.obj K) ≫
      R₃.mapDerivedCategory.map ((derivedNatIso α).hom.app (DerivedCategory.Q.obj K) ≫
        (derivedCompIso L₁ L₂).inv.app (DerivedCategory.Q.obj K)) =
    (exactDerivedAdjunction a₁).unit.app (DerivedCategory.Q.obj K) ≫
      R₁.mapDerivedCategory.map ((exactDerivedAdjunction a₂).unit.app
        (L₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K))) ≫
      (derivedCompIso R₂ R₁).hom.app _ ≫ (derivedNatIso β).inv.app _ := by
  let Q := (DerivedCategory.Q : CochainComplex A ℤ ⥤ _)
  let K₁ := (L₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let Z := (L₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁
  let ψ : L₂.mapDerivedCategory.obj (L₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj Z :=
    L₂.mapDerivedCategory.mapIso (L₁.mapDerivedCategoryFactors.app K) ≪≫
      L₂.mapDerivedCategoryFactors.app K₁

  have hL : (derivedCompIso L₁ L₂).inv.app (DerivedCategory.Q.obj K) =
      (L₁ ⋙ L₂).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (L₁ ⋙ L₂)) (.up ℤ)).inv.app K) ≫ ψ.inv := by
    rw [← cancel_epi ((derivedCompIso L₁ L₂).hom.app _), Iso.hom_inv_id_app, derivedCompIso_Q]
    simp [ψ, K₁, ← DerivedCategory.Q.map_comp_assoc]

  have hB : (derivedNatIso β).inv.app (DerivedCategory.Q.obj Z) =
      (R₂ ⋙ R₁).mapDerivedCategoryFactors.hom.app Z ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex β (.up ℤ)).inv.app Z) ≫
        R₃.mapDerivedCategoryFactors.inv.app Z := by
    rw [← cancel_epi ((derivedNatIso β).hom.app _), Iso.hom_inv_id_app, derivedNatIso_Q]
    simp [← DerivedCategory.Q.map_comp_assoc]

  have hT : (derivedCompIso R₂ R₁).hom.app (L₂.mapDerivedCategory.obj (L₁.mapDerivedCategory.obj
        (DerivedCategory.Q.obj K))) ≫
      (derivedNatIso β).inv.app (L₂.mapDerivedCategory.obj (L₁.mapDerivedCategory.obj
        (DerivedCategory.Q.obj K))) =
      R₁.mapDerivedCategory.map (R₂.mapDerivedCategory.map ψ.hom) ≫
        (derivedCompIso R₂ R₁).hom.app (DerivedCategory.Q.obj Z) ≫
        (derivedNatIso β).inv.app (DerivedCategory.Q.obj Z) ≫ R₃.mapDerivedCategory.map ψ.inv := by
    have n1 := (derivedCompIso R₂ R₁).hom.naturality ψ.hom
    have n2 := (derivedNatIso β).inv.naturality ψ.hom
    simp only [Functor.comp_map, Functor.comp_obj] at n1 n2
    rw [reassoc_of% n1, reassoc_of% n2, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

  have e1 : (exactDerivedAdjunction a₂).unit.app (L₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      L₁.mapDerivedCategoryFactors.hom.app K ≫
        (exactDerivedAdjunction a₂).unit.app (DerivedCategory.Q.obj K₁) ≫
        R₂.mapDerivedCategory.map (L₂.mapDerivedCategory.map (L₁.mapDerivedCategoryFactors.inv.app K)) := by
    have n := (exactDerivedAdjunction a₂).unit.naturality (L₁.mapDerivedCategoryFactors.inv.app K)
    simp only [Functor.id_map, Functor.comp_map, Functor.comp_obj] at n
    rw [← n, Iso.hom_inv_id_app_assoc]
  rw [hT, e1, hL, hB, exactDerivedAdjunction_unit_Q, exactDerivedAdjunction_unit_Q,
    exactDerivedAdjunction_unit_Q, derivedNatIso_Q, derivedCompIso_Q]
  simp only [ψ, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.id_comp,
    Category.comp_id, CategoryTheory.Functor.map_id, Functor.comp_obj]
  have hid : L₂.mapDerivedCategoryFactors.inv.app K₁ ≫
      L₂.mapDerivedCategory.map (𝟙 (DerivedCategory.Q.obj K₁)) ≫ L₂.mapDerivedCategoryFactors.hom.app K₁ = 𝟙 _ := by
    simp
  erw [hid]
  rw [show R₂.mapDerivedCategory.map
      (𝟙 ((L₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj K₁)) = 𝟙 _ from
      CategoryTheory.Functor.map_id _ _]
  erw [Category.id_comp (R₂.mapDerivedCategoryFactors.hom.app Z)]
  erw [Iso.inv_hom_id_app]
  erw [Category.comp_id (DerivedCategory.Q.map
    ((WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a₂).unit.app K₁))]
  rw [Functor.map_comp R₃.mapDerivedCategory (DerivedCategory.Q.map _)]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
  erw [Iso.inv_hom_id_app_assoc]
  have n3 := R₃.mapDerivedCategoryFactors.inv.naturality
    ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app K ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (L₁ ⋙ L₂)) (ComplexShape.up ℤ)).inv.app K)
  simp only [Functor.comp_map] at n3
  erw [← n3]
  simp only [← DerivedCategory.Q.map_comp_assoc, Category.assoc]
  congr 1
  congr 1
  ext n
  change a₃.unit.app (K.X n) ≫ R₃.map (α.hom.app (K.X n) ≫ 𝟙 _) =
    a₁.unit.app (K.X n) ≫ R₁.map (a₂.unit.app (L₁.obj (K.X n))) ≫ 𝟙 _ ≫ β.inv.app _
  simp only [Category.comp_id, Category.id_comp]
  exact h (K.X n)

private theorem unit_comp
    (h : ∀ X, a₃.unit.app X ≫ R₃.map (α.hom.app X) =
      a₁.unit.app X ≫ R₁.map (a₂.unit.app (L₁.obj X)) ≫ β.inv.app (L₂.obj (L₁.obj X)))
    (M : DerivedCategory A) :
    (exactDerivedAdjunction a₃).unit.app M ≫
      R₃.mapDerivedCategory.map ((derivedNatIso α).hom.app M ≫ (derivedCompIso L₁ L₂).inv.app M) =
    (exactDerivedAdjunction a₁).unit.app M ≫
      R₁.mapDerivedCategory.map ((exactDerivedAdjunction a₂).unit.app (L₁.mapDerivedCategory.obj M)) ≫
      (derivedCompIso R₂ R₁).hom.app _ ≫ (derivedNatIso β).inv.app _ := by
  let τ₁ : 𝟭 (DerivedCategory A) ⟶ (L₁.mapDerivedCategory ⋙ L₂.mapDerivedCategory) ⋙ R₃.mapDerivedCategory :=
    (exactDerivedAdjunction a₃).unit ≫
      Functor.whiskerRight ((derivedNatIso α).hom ≫ (derivedCompIso L₁ L₂).inv) R₃.mapDerivedCategory
  let τ₂ : 𝟭 (DerivedCategory A) ⟶ (L₁.mapDerivedCategory ⋙ L₂.mapDerivedCategory) ⋙ R₃.mapDerivedCategory :=
    (exactDerivedAdjunction a₁).unit ≫
      Functor.whiskerRight (Functor.whiskerLeft L₁.mapDerivedCategory (exactDerivedAdjunction a₂).unit)
        R₁.mapDerivedCategory ≫
      Functor.whiskerLeft (L₁.mapDerivedCategory ⋙ L₂.mapDerivedCategory)
        ((derivedCompIso R₂ R₁).hom ≫ (derivedNatIso β).inv)
  have hτ : τ₁ = τ₂ := Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (fun K ↦ by
      simpa [τ₁, τ₂] using unit_comp_Q a₁ a₂ a₃ α β h K)
  simpa [τ₁, τ₂] using congrArg (fun τ ↦ τ.app M) hτ

end WeilConjectures.Etale.L2ru

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

open L2ru

/-- Units of the derived extension by zero along a composite of open immersions -/
theorem _root_.solution {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P)
    [IsOpenImmersion t] (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (oSA (v ≫ t)).unit.app K ≫ (pullPlus (restr (v ≫ t))).map ((pPSC v t).hom.app K) =
      (oSA v).unit.app K ≫ (pullPlus (restr v)).map ((oSA t).unit.app ((pullPlus (shriek v)).obj K)) ≫
        (pullPlusRestrComp v t).inv.app ((pullPlus (shriek t)).obj ((pullPlus (shriek v)).obj K)) := by
  have h : ∀ Y, (shriekAdj (v ≫ t)).unit.app Y ≫ (restr (v ≫ t)).map ((shriekCompIso v t).hom.app Y) =
      (shriekAdj v).unit.app Y ≫ (restr v).map ((shriekAdj t).unit.app ((shriek v).obj Y)) ≫
        (restrCompIso v t).inv.app ((shriek t).obj ((shriek v).obj Y)) := by
    intro Y
    have := congr_app (Adjunction.unit_leftAdjointUniq_hom (shriekAdj (v ≫ t))
      (((shriekAdj v).comp (shriekAdj t)).ofNatIsoRight (restrCompIso v t).symm)) Y
    simpa [shriekCompIso] using this
  have key := unit_comp (shriekAdj v) (shriekAdj t) (shriekAdj (v ≫ t)) (shriekCompIso v t)
    (restrCompIso v t) h (DerivedCategory.Plus.ι.obj K)
  have hU : ∀ {Y Z : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)),
      DerivedCategory.Plus.ι.map ((oSA j).unit.app M) =
        (exactDerivedAdjunction (shriekAdj j)).unit.app (DerivedCategory.Plus.ι.obj M) := by
    intro Y Z j _ M
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp only [WeilConjectures.TraceFormula.Additivity.pullPlusιIso, ObjectProperty.liftCompιIso, Iso.refl_inv, NatTrans.id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hR : DerivedCategory.Plus.ι.map ((pullPlusRestrComp v t).inv.app
        ((pullPlus (shriek t)).obj ((pullPlus (shriek v)).obj K))) =
      (derivedCompIso (restr t) (restr v)).hom.app _ ≫ (derivedNatIso (restrCompIso v t)).inv.app _ :=
    congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
      (X := pullPlus (restr t) ⋙ pullPlus (restr v)) (Y := pullPlus (restr (v ≫ t)))
      (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
        (derivedNatIso (restrCompIso v t) ≪≫ (derivedCompIso (restr t) (restr v)).symm)).inv) _
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp]
  have hP : ∀ {Y Z : Scheme.{0}} (F : SmallEtaleAbelianSheaf Y ⥤ SmallEtaleAbelianSheaf Z) [F.Additive]
      [PreservesFiniteLimits F] [PreservesFiniteColimits F] {M N : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)}
      (f : M ⟶ N), DerivedCategory.Plus.ι.map ((pullPlus F).map f) =
        F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f) := by intros; rfl
  rw [hU, hU, hR, hP, hP, hU, WeilConjectures.Etale.iota_map_pullPlusShriekComp]
  exact key

end WeilConjectures.Etale
end

end
