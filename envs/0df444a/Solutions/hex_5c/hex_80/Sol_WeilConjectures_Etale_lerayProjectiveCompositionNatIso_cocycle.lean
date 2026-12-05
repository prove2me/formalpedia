-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:58:28.146333+00:00
-- url     : https://prove2.me/submissions/786dfef0-4494-42ba-b75f-cb1f8d34f31e

import Mathlib
import Theorems.hex_fa.hex_c2.Thm_WeilConjectures_Etale_cT_lerayProjectiveCompositionNatIso_tower
import Theorems.hex_cc.hex_59.Thm_WeilConjectures_Etale_exists_lerayModelTower_corners
import Theorems.hex_39.hex_75.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeFirst
import Theorems.hex_04.hex_72.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeSecond
import Theorems.hex_61.hex_0a.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeTotal
import Theorems.hex_31.hex_46.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_natural
import Theorems.hex_d6.hex_cb.Thm_WeilConjectures_Etale_nonempty_lerayModelTower

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_cocycle`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma c_ind_congr_w {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w₁ w₂ : S ⟶ Spec (.of K)) (e : w₁ = w₂)
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w₁)] [LocallyOfFiniteType (q ≫ w₁)]
    [LocallyOfFiniteType (p ≫ w₂)] [LocallyOfFiniteType (q ≫ w₂)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w₁ j p k q hp hq h E hE = lerayIndependentNatIso w₂ j p k q hp hq h E hE := by
  subst e
  rfl

private theorem cocycle_abs {𝒟 𝒳 𝒴₁ 𝒴₂ 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴₁]
    [Category* 𝒴₂] [Category* 𝒮] (E : 𝒟 ⥤ 𝒳) (L₁ L₁' : 𝒳 ⥤ 𝒴₁) (L₂ L₂' : 𝒴₁ ⥤ 𝒴₂)
    (L₁₂ L₁₂' : 𝒳 ⥤ 𝒴₂) (Lk Lu : 𝒴₁ ⥤ 𝒮) (L₃ : 𝒴₂ ⥤ 𝒮) (Lj : 𝒳 ⥤ 𝒮)
    (P1 : E ⋙ Lj ≅ E ⋙ L₁ ⋙ Lk) (P1u : E ⋙ Lj ≅ E ⋙ L₁ ⋙ Lu) (P1' : E ⋙ Lj ≅ E ⋙ L₁' ⋙ Lu)
    (P2 : (E ⋙ L₁) ⋙ Lk ≅ (E ⋙ L₁) ⋙ L₂ ⋙ L₃) (P2u : (E ⋙ L₁) ⋙ Lu ≅ (E ⋙ L₁) ⋙ L₂ ⋙ L₃)
    (P2u' : (E ⋙ L₁) ⋙ Lu ≅ (E ⋙ L₁) ⋙ L₂' ⋙ L₃) (P2' : (E ⋙ L₁') ⋙ Lu ≅ (E ⋙ L₁') ⋙ L₂' ⋙ L₃)
    (P3 : E ⋙ Lj ≅ E ⋙ L₁₂ ⋙ L₃) (P3' : E ⋙ Lj ≅ E ⋙ L₁₂' ⋙ L₃)
    (P4 : E ⋙ L₁₂ ≅ E ⋙ L₁ ⋙ L₂) (P4a : E ⋙ L₁₂' ≅ E ⋙ L₁ ⋙ L₂) (P4b : E ⋙ L₁₂' ≅ E ⋙ L₁ ⋙ L₂')
    (P4' : E ⋙ L₁₂' ≅ E ⋙ L₁' ⋙ L₂')
    (Ik : (E ⋙ L₁) ⋙ Lk ≅ (E ⋙ L₁) ⋙ Lu) (I₁ I₁'' : E ⋙ L₁ ≅ E ⋙ L₁')
    (I₂ : (E ⋙ L₁) ⋙ L₂ ≅ (E ⋙ L₁) ⋙ L₂') (I₁₂ : E ⋙ L₁₂ ≅ E ⋙ L₁₂')
    (R1 : P1u = P1 ≪≫ (Functor.associator E L₁ Lk).symm ≪≫ Ik ≪≫ Functor.associator E L₁ Lu)
    (R2 : P1' = P1u ≪≫ (Functor.associator E L₁ Lu).symm ≪≫ Functor.isoWhiskerRight I₁ Lu ≪≫
      Functor.associator E L₁' Lu)
    (R3 : P2 = Ik ≪≫ P2u)
    (R4 : P2u' = P2u ≪≫ (Functor.associator (E ⋙ L₁) L₂ L₃).symm ≪≫ Functor.isoWhiskerRight I₂ L₃ ≪≫
      Functor.associator (E ⋙ L₁) L₂' L₃)
    (R5 : Functor.whiskerRight I₁.hom Lu ≫ P2'.hom = P2u'.hom ≫ Functor.whiskerRight I₁.hom (L₂' ⋙ L₃))
    (R6 : P3' = P3 ≪≫ (Functor.associator E L₁₂ L₃).symm ≪≫ Functor.isoWhiskerRight I₁₂ L₃ ≪≫
      Functor.associator E L₁₂' L₃)
    (R7 : P4 = I₁₂ ≪≫ P4a)
    (R8 : P4b = P4a ≪≫ (Functor.associator E L₁ L₂).symm ≪≫ I₂ ≪≫ Functor.associator E L₁ L₂')
    (R9 : P4' = P4b ≪≫ (Functor.associator E L₁ L₂').symm ≪≫ Functor.isoWhiskerRight I₁'' L₂' ≪≫
      Functor.associator E L₁' L₂')
    (hI : I₁'' = I₁)
    (R10 : P1' ≪≫ (Functor.associator E L₁' Lu).symm ≪≫ P2' =
      P3' ≪≫ (Functor.associator E L₁₂' L₃).symm ≪≫
        Functor.isoWhiskerRight (P4' ≪≫ (Functor.associator E L₁' L₂').symm) L₃ ≪≫
        Functor.associator (E ⋙ L₁') L₂' L₃) :
    P1 ≪≫ (Functor.associator E L₁ Lk).symm ≪≫ P2 =
      P3 ≪≫ (Functor.associator E L₁₂ L₃).symm ≪≫
        Functor.isoWhiskerRight (P4 ≪≫ (Functor.associator E L₁ L₂).symm) L₃ ≪≫
        Functor.associator (E ⋙ L₁) L₂ L₃ := by
  have eP2' : P2' = (Functor.isoWhiskerRight I₁ Lu).symm ≪≫ P2u' ≪≫ Functor.isoWhiskerRight I₁ (L₂' ⋙ L₃) := by
    ext1
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv]
    rw [← R5, ← Category.assoc, ← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id',
      Category.id_comp]
  have eP1' : P1' = (P3' ≪≫ (Functor.associator E L₁₂' L₃).symm ≪≫
        Functor.isoWhiskerRight (P4' ≪≫ (Functor.associator E L₁' L₂').symm) L₃ ≪≫
        Functor.associator (E ⋙ L₁') L₂' L₃) ≪≫ ((Functor.associator E L₁' Lu).symm ≪≫ P2').symm := by
    rw [← R10]
    ext x
    simp
  have eP1u : P1u = P1' ≪≫ ((Functor.associator E L₁ Lu).symm ≪≫ Functor.isoWhiskerRight I₁ Lu ≪≫
      Functor.associator E L₁' Lu).symm := by
    rw [R2]
    ext x
    simp
  have eP1 : P1 = P1u ≪≫ ((Functor.associator E L₁ Lk).symm ≪≫ Ik ≪≫ Functor.associator E L₁ Lu).symm := by
    rw [R1]
    ext x
    simp
  clear R1 R2 R10 R5
  subst eP1 eP1u eP1' eP2' R4 R6 R9 R8 R7 R3 hI
  ext x
  simp

/-- Cocycle condition for the Leray composition isomorphisms -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y₁ Y₂ S P Q₁ M₃ A₁ A₂ A₁₂ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k₁ : Y₁ ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (i₃ : Y₂ ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ S) [IsProper r₃]
    (v₁ : X ⟶ A₁) [IsOpenImmersion v₁] (s₁ : A₁ ⟶ Y₁) [IsProper s₁]
    (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (s₂ : A₂ ⟶ Y₂) [IsProper s₂]
    (v₁₂ : X ⟶ A₁₂) [IsOpenImmersion v₁₂] (s₁₂ : A₁₂ ⟶ Y₂) [IsProper s₁₂]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (r₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y₁]
    (hp : LocallyProjective K p) (hq₁ : LocallyProjective K q₁) (hr₃ : LocallyProjective K r₃)
    (hs₁ : LocallyProjective K s₁) (hs₂ : LocallyProjective K s₂) (hs₁₂ : LocallyProjective K s₁₂)
    (hA : j ≫ p = ((v₁ ≫ s₁) ≫ k₁) ≫ q₁) (hB : k₁ ≫ q₁ = ((v₂ ≫ s₂) ≫ i₃) ≫ r₃)
    (hC : j ≫ p = ((v₁₂ ≫ s₁₂) ≫ i₃) ≫ r₃) (hD : v₁₂ ≫ s₁₂ = ((v₁ ≫ s₁) ≫ v₂) ≫ s₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k₁ q₁ v₁ s₁ hp hq₁ hs₁ hA E hE ≪≫
        (Functor.associator E (lerayShriekAb v₁ s₁) (lerayShriekAb k₁ q₁)).symm ≪≫
        lerayProjectiveCompositionNatIso w k₁ q₁ i₃ r₃ v₂ s₂ hq₁ hr₃ hs₂ hB (E ⋙ lerayShriekAb v₁ s₁)
          (lerayLevelDiagram_comp_shriek v₁ s₁ E hE) =
      lerayProjectiveCompositionNatIso w j p i₃ r₃ v₁₂ s₁₂ hp hr₃ hs₁₂ hC E hE ≪≫
        (Functor.associator E (lerayShriekAb v₁₂ s₁₂) (lerayShriekAb i₃ r₃)).symm ≪≫
        Functor.isoWhiskerRight
          (lerayProjectiveCompositionNatIso (i₃ ≫ (r₃ ≫ w)) v₁₂ s₁₂ v₂ s₂ v₁ s₁ hs₁₂ hs₂ hs₁ hD E hE ≪≫
            (Functor.associator E (lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂)).symm) (lerayShriekAb i₃ r₃) ≪≫
        Functor.associator (E ⋙ lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂) (lerayShriekAb i₃ r₃) := by
  have hT : j ≫ p = (((v₁ ≫ s₁) ≫ (v₂ ≫ s₂)) ≫ i₃) ≫ r₃ := by
    rw [hA, Category.assoc, hB]; simp only [Category.assoc]
  obtain ⟨Tw⟩ := nonempty_lerayModelTower w j p i₃ r₃ k₁ q₁ (v₁ ≫ s₁) (v₂ ≫ s₂) hp hr₃ hq₁ hB hT
  obtain ⟨A₁', A₂', A₁₂', v₁', s₁', v₂', s₂', v₁₂', s₁₂', t₂, t₁₂, τ, π, _, _, _, _, _, _, hs₁', hs₂', hs₁₂',
    _, _, _, _, hπ, H₂, Hπ, Hτ, H₁₂, H₁, hf₁, hf₂, hf₁₂, hπs, hv₂, hv₁, hv₁τ⟩ :=
    exists_lerayModelTower_corners w j p i₃ r₃ (v₁ ≫ s₁) (v₂ ≫ s₂) Tw
  have : LocallyOfFiniteType ((Tw.b₂ ≫ r₃) ≫ w) := by rw [Category.assoc]; infer_instance
  have hb := Tw.b₂r₃Projective
  have hBu : Tw.u₂ ≫ (Tw.b₂ ≫ r₃) = ((v₂ ≫ s₂) ≫ i₃) ≫ r₃ := by rw [← Category.assoc, Tw.right₂]
  have hB' : Tw.u₂ ≫ (Tw.b₂ ≫ r₃) = ((v₂' ≫ s₂') ≫ i₃) ≫ r₃ := by rw [hf₂, hBu]
  have hk₁ : k₁ ≫ q₁ = Tw.u₂ ≫ (Tw.b₂ ≫ r₃) := hB.trans hBu.symm
  have hA₁u : j ≫ p = ((v₁ ≫ s₁) ≫ Tw.u₂) ≫ (Tw.b₂ ≫ r₃) := by
    rw [hA, Category.assoc, hk₁]; simp only [Category.assoc]
  have hA' : j ≫ p = ((v₁' ≫ s₁') ≫ Tw.u₂) ≫ (Tw.b₂ ≫ r₃) := by rw [hf₁, hA₁u]
  have hC' : j ≫ p = ((v₁₂' ≫ s₁₂') ≫ i₃) ≫ r₃ := by rw [hf₁₂, hT]
  have hD₁ : v₁₂' ≫ s₁₂' = ((v₁ ≫ s₁) ≫ v₂) ≫ s₂ := by rw [hf₁₂]; simp only [Category.assoc]
  have hD₂ : v₁₂' ≫ s₁₂' = ((v₁ ≫ s₁) ≫ v₂') ≫ s₂' := by
    rw [hf₁₂, Category.assoc (v₁ ≫ s₁) v₂' s₂', hf₂]
  have hD' : v₁₂' ≫ s₁₂' = ((v₁' ≫ s₁') ≫ v₂') ≫ s₂' := by rw [hf₁]; exact hD₂
  have h12 : v₁₂ ≫ s₁₂ = v₁₂' ≫ s₁₂' := hD.trans hD₁.symm
  have hE₁ := lerayLevelDiagram_comp_shriek v₁ s₁ E hE
  have hE₁' := lerayLevelDiagram_comp_shriek v₁' s₁' E hE
  have R1 := lerayProjectiveCompositionNatIso_changeSecond w j p k₁ q₁ Tw.u₂ (Tw.b₂ ≫ r₃) v₁ s₁ hp hq₁ hb
    hs₁ hk₁ hA hA₁u E hE
  have R2 := lerayProjectiveCompositionNatIso_changeFirst w j p Tw.u₂ (Tw.b₂ ≫ r₃) v₁ s₁ v₁' s₁' hp hb hs₁
    hs₁' hf₁.symm hA₁u hA' E hE
  have R3 := lerayProjectiveCompositionNatIso_changeTotal w Tw.u₂ (Tw.b₂ ≫ r₃) k₁ q₁ i₃ r₃ v₂ s₂ hb hq₁ hr₃
    hs₂ hBu hB (E ⋙ lerayShriekAb v₁ s₁) hE₁
  have R4 := lerayProjectiveCompositionNatIso_changeFirst w Tw.u₂ (Tw.b₂ ≫ r₃) i₃ r₃ v₂ s₂ v₂' s₂' hb hr₃ hs₂
    hs₂' hf₂.symm hBu hB' (E ⋙ lerayShriekAb v₁ s₁) hE₁
  have R5 := lerayProjectiveCompositionNatIso_natural w Tw.u₂ (Tw.b₂ ≫ r₃) i₃ r₃ v₂' s₂' hb hr₃ hs₂' hB'
    (E ⋙ lerayShriekAb v₁ s₁) (E ⋙ lerayShriekAb v₁' s₁') hE₁ hE₁'
    (lerayIndependentNatIso (Tw.u₂ ≫ ((Tw.b₂ ≫ r₃) ≫ w)) v₁ s₁ v₁' s₁' hs₁ hs₁' hf₁.symm E hE).hom
  have R6 := lerayProjectiveCompositionNatIso_changeFirst w j p i₃ r₃ v₁₂ s₁₂ v₁₂' s₁₂' hp hr₃ hs₁₂ hs₁₂'
    h12 hC hC' E hE
  have R7 := lerayProjectiveCompositionNatIso_changeTotal (i₃ ≫ (r₃ ≫ w)) v₁₂' s₁₂' v₁₂ s₁₂ v₂ s₂ v₁ s₁
    hs₁₂' hs₁₂ hs₂ hs₁ hD₁ hD E hE
  have R8 := lerayProjectiveCompositionNatIso_changeSecond (i₃ ≫ (r₃ ≫ w)) v₁₂' s₁₂' v₂ s₂ v₂' s₂' v₁ s₁
    hs₁₂' hs₂ hs₂' hs₁ hf₂.symm hD₁ hD₂ E hE
  have R9 := lerayProjectiveCompositionNatIso_changeFirst (i₃ ≫ (r₃ ≫ w)) v₁₂' s₁₂' v₂' s₂' v₁ s₁ v₁' s₁'
    hs₁₂' hs₂' hs₁ hs₁' hf₁.symm hD₂ hD' E hE
  have hI := c_ind_congr_w (v₂' ≫ (s₂' ≫ (i₃ ≫ (r₃ ≫ w)))) (Tw.u₂ ≫ ((Tw.b₂ ≫ r₃) ≫ w))
    (by have := congrArg (· ≫ w) hB'; simp only [Category.assoc] at this ⊢; exact this.symm)
    v₁ s₁ v₁' s₁' hs₁ hs₁' hf₁.symm E hE
  have R10 := cT.lerayProjectiveCompositionNatIso_tower w j p i₃ r₃ (v₁ ≫ s₁) (v₂ ≫ s₂) Tw hp hr₃
    v₁' s₁' v₂' s₂' v₁₂' s₁₂' hs₁' hs₂' hs₁₂' t₂ t₁₂ τ π hπ H₂ Hπ Hτ H₁₂ H₁ hf₁ hf₂ hπs hv₂ hv₁ hv₁τ
    hA' hB' hC' hD' E hE hE₁'
  exact cocycle_abs E (lerayShriekAb v₁ s₁) (lerayShriekAb v₁' s₁') (lerayShriekAb v₂ s₂)
    (lerayShriekAb v₂' s₂') (lerayShriekAb v₁₂ s₁₂) (lerayShriekAb v₁₂' s₁₂') (lerayShriekAb k₁ q₁)
    (lerayShriekAb Tw.u₂ (Tw.b₂ ≫ r₃)) (lerayShriekAb i₃ r₃) (lerayShriekAb j p)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3 R4 R5 R6 R7 R8 R9 hI R10

end WeilConjectures.Etale
end

end
