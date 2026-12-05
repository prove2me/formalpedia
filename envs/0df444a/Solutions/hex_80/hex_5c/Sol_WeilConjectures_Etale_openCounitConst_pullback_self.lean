-- Prove2me | solution 1 for WeilConjectures.Etale.openCounitConst_pullback_self
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:07.221393+00:00
-- url     : https://prove2.me/submissions/3e6b313b-8b41-475e-84f9-793c65608f27

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Theorems.hex_0b.hex_b3.Thm_WeilConjectures_Etale_restrCartesianMate_id_const

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openCounitConst_pullback_self`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback

theorem shriekIdIso_hom_counit (X : Scheme.{0}) (B : SmallEtaleAbelianSheaf X) :
    (shriekIdIso X).hom.app B =
      (shriek (𝟙 X)).map ((restrIdIso X).inv.app B) ≫ (shriekAdj (𝟙 X)).counit.app B := by
  let A := shriekAdj (𝟙 X)
  let C := Adjunction.id.ofNatIsoRight (restrIdIso X).symm
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app A C B
  have hC : C.unit.app B = (restrIdIso X).inv.app B := by
    exact (TraceFormula.Glue.unit_ofNatIsoRight_app Adjunction.id (restrIdIso X).symm B).trans
      (Category.id_comp _)
  rw [hC] at h
  exact ((A.homEquiv B B).symm_apply_apply _).symm.trans
    ((congrArg (A.homEquiv B B).symm h).trans (A.homEquiv_counit B B _))

end WeilConjectures.Etale.TraceFlat
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.Etale.TraceFlat (shriekCartesian_counit shriekIdIso_hom_counit)

local notation "PB" => smallEtalePullback

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rt_occ_app {W X : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (A : Ab.{1}) :
    (openCounitConst ι).app A = (shriek ι).map (constIso ι A).inv ≫
      (shriek ι).map ((restrIsoPullback ι).inv.app (const X A)) ≫ (shriekAdj ι).counit.app (const X A) := by
  simp only [openCounitConst, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.id_comp, constIso, Iso.app_inv, Category.assoc]
  erw [Category.comp_id]

private lemma rt_map4 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {a b c d e b' : 𝒞}
    (x₁ : a ⟶ b) (x₂ : b ⟶ c) (x₃ : c ⟶ d) (x₄ : d ⟶ e) (y₁ : a ⟶ b') (y₂ : b' ⟶ e)
    (h : x₁ ≫ x₂ ≫ x₃ ≫ x₄ = y₁ ≫ y₂) {Z : 𝒟} (z : F.obj e ⟶ Z) :
    F.map x₁ ≫ F.map x₂ ≫ F.map x₃ ≫ F.map x₄ ≫ z = F.map y₁ ≫ F.map y₂ ≫ z := by
  have h' := congrArg F.map h
  simp only [Functor.map_comp] at h'
  simp only [← Category.assoc] at h' ⊢
  rw [h']

/-- The counit of an open immersion pulled back along itself, on constant sheaves -/
theorem _root_.solution {W X : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ']
    (hj : IsPullback (𝟙 W) (𝟙 W) σ' σ') (Λ : Ab.{1}) :
    (PB σ').map ((openCounitConst σ').app Λ) ≫ (constIso σ' Λ).hom =
      (shriekCartesianIso σ' σ' (𝟙 W) (𝟙 W) hj).hom.app (const W Λ) ≫
        (shriekIdIso W).hom.app ((PB (𝟙 W)).obj (const W Λ)) ≫ (constIso (𝟙 W) Λ).hom := by
  have c := shriekCartesian_counit σ' σ' (𝟙 W) (𝟙 W) hj (const X Λ)
  have n := (shriekCartesianIso σ' σ' (𝟙 W) (𝟙 W) hj).hom.naturality
    ((constIso σ' Λ).inv ≫ (restrIsoPullback σ').inv.app (const X Λ))
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at n
  have e1 := (shriekAdj (𝟙 W)).counit.naturality (constIso σ' Λ).hom
  have e2 := (shriekAdj (𝟙 W)).counit.naturality (constIso (𝟙 W) Λ).hom
  simp only [Functor.comp_map, Functor.id_map] at e1 e2
  rw [rt_occ_app, shriekIdIso_hom_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [← c]
  simp only [Category.assoc]
  rw [reassoc_of% n, ← e1, ← e2]
  exact congrArg (fun t ↦ (shriekCartesianIso σ' σ' (𝟙 W) (𝟙 W) hj).hom.app (const W Λ) ≫ t)
    (rt_map4 (shriek (𝟙 W)) _ _ _ _ _ _ (WeilConjectures.Etale.restrCartesianMate_id_const σ' hj Λ) _)

end WeilConjectures.Etale
end

end
