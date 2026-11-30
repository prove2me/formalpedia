-- Prove2me | solution 1 for UpperTheory.exists_coefficient_equiv_cohomology_of_elements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:55:28.541945+00:00
-- url     : https://prove2.me/submissions/0f5a9c5c-faeb-4bb2-b910-f2e3e4b3bc2c

import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
import Definitions.hex_0c.hex_08.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCoefficientEquivCohomologyOfElements
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
namespace UpperTheory.CmpR
variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R]
private theorem cmp_pull {Q P : C ⥤ Type} (u : Q ⟶ P) (F : C ⥤ ModuleCat.{0} R) (j : ℕ)
    (y : TH P (ulF F) j) :
    (elMor u F).pull j ((cmp P F).hom.mapH j y) = (cmp Q F).hom.mapH j (tPull u (ulF F) j y) := by
  obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx (elF P (zm (ulF F)))) j).1 y
  rfl
end UpperTheory.CmpR
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
open UpperTheory.CmpR
namespace UpperTheory
theorem _root_.solution :
    ∀ (C : Type 1) [Category.{0} C] (R : Type) [CommRing R] (F : C ⥤ ModuleCat.{0} R),
        ∃ (F' : Coef C) (c : ∀ A, F.obj A ≃+ F'.obj A) (e : ∀ (P : C ⥤ Type) (j : ℕ), CH.H (CategoryOfElements.π P ⋙ F) j ≃+ TH P F' j),
          (∀ {A B : C} (φ : A ⟶ B) (x : F.obj A), c B ((F.map φ).hom x) = (F'.map φ).hom (c A x)) ∧
          ∀ {Q P : C ⥤ Type} (u : Q ⟶ P) (m : CH.Mor (CategoryOfElements.π P ⋙ F) (CategoryOfElements.π Q ⋙ F) (RingHom.id R)),
            ∀ h : m.G = CategoryOfElements.map u, (∀ T x, HEq (m.τ T x) x) → ∀ j x, e Q j (m.pull j x) = tPull u F' j (e P j x) := by
  intro C _ R _ F
  refine ⟨ulF F, fun A => AddEquiv.ulift.symm, fun P j => (cmpE P F j).symm, fun φ x => rfl, ?_⟩
  intro Q P u m h hτ j x
  obtain ⟨G, τ, nat⟩ := m
  dsimp only at h hτ
  subst h
  have hτ' : τ = (elMor u F).τ := by
    funext T
    ext x
    exact eq_of_heq (hτ T x)
  subst hτ'
  apply (cmpE Q F j).symm.symm.injective
  obtain ⟨y, rfl⟩ := (cmpE P F j).surjective x
  simp only [AddEquiv.symm_symm, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  exact cmp_pull u F j y
end UpperTheory
