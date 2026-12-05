-- Prove2me | solution 1 for WeilConjectures.Etale.Cech.arrows_compatible_of_dC_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:52.69009+00:00
-- url     : https://prove2.me/submissions/3c1d84f9-b299-4baf-a7cc-5060dfc7b5bc

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Cech.arrows_compatible_of_dC_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]

variable (J : GrothendieckTopology C)

variable {J}

/-- A closed Čech 0-cochain is a compatible family -/
theorem _root_.solution (G : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {U : C}
    (𝒰 : Family.{u + 1} U) (x : Cochain 𝒰 G 0) (hx : dC 𝒰 G 0 x = 0) :
    Presieve.Arrows.Compatible (G ⋙ forget AddCommGrpCat) (fun τ : Fin 1 → 𝒰.ι ↦ base 𝒰 τ) x := by
  intro τ₁ τ₂ Z g₁ g₂ hg
  let σ : Fin 2 → 𝒰.ι := Fin.cons (τ₁ 0) τ₂
  let k : Z ⟶ nerve 𝒰 σ := WidePullback.lift (g₁ ≫ base 𝒰 τ₁)
    (fun m ↦ Fin.cases (motive := fun m ↦ Z ⟶ 𝒰.V (σ m)) (g₁ ≫ proj 𝒰 τ₁ 0)
      (fun m' ↦ g₂ ≫ proj 𝒰 τ₂ m') m)
    (fun m ↦ by
      induction m using Fin.cases with
      | zero =>
        show (g₁ ≫ proj 𝒰 τ₁ 0) ≫ arr 𝒰 τ₁ 0 = g₁ ≫ base 𝒰 τ₁
        rw [Category.assoc, WidePullback.π_arrow]
      | succ m' =>
        show (g₂ ≫ proj 𝒰 τ₂ m') ≫ arr 𝒰 τ₂ m' = g₁ ≫ base 𝒰 τ₁
        rw [Category.assoc, WidePullback.π_arrow]
        exact hg.symm)
  have hk₀ : k ≫ nerveMap 𝒰 σ (Fin.succAbove 0) = g₂ := by
    apply WidePullback.hom_ext
    · intro m
      rw [Category.assoc]
      erw [nerveMap_proj]
      exact WidePullback.lift_π _ _ _ _ _
    · rw [Category.assoc]
      erw [nerveMap_base, WidePullback.lift_base]
      exact hg
  have hσ₁ : σ ∘ Fin.succAbove 1 = τ₁ := funext fun m ↦ by fin_cases m; rfl
  have hk₁ : k ≫ nerveMap 𝒰 σ (Fin.succAbove 1) ≫ eqToHom (congrArg (nerve 𝒰) hσ₁) = g₁ := by
    apply WidePullback.hom_ext
    · intro m
      fin_cases m
      rw [Category.assoc, Category.assoc]
      erw [eqToHom_proj 𝒰 hσ₁]
      rw [← Category.assoc (nerveMap 𝒰 σ _)]
      erw [nerveMap_proj]
      show k ≫ proj 𝒰 σ 0 ≫ 𝟙 _ = g₁ ≫ proj 𝒰 τ₁ 0
      rw [Category.comp_id]
      exact WidePullback.lift_π _ _ _ _ 0
    · rw [Category.assoc, Category.assoc]
      erw [eqToHom_base 𝒰 hσ₁, nerveMap_base, WidePullback.lift_base]
  have h1 : G.map (nerveMap 𝒰 σ (Fin.succAbove 0)).op (x τ₂) =
      G.map (nerveMap 𝒰 σ (Fin.succAbove 1)).op (x (σ ∘ Fin.succAbove 1)) := by
    have h0 := congr_fun hx σ
    rw [dC_apply, Fin.sum_univ_two] at h0
    have e : (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) = 1 := by simp
    have e' : (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) = -1 := by simp
    rw [e, e', one_smul, neg_one_smul, ← sub_eq_add_neg, Pi.zero_apply, sub_eq_zero] at h0
    exact h0
  change G.map g₁.op (x τ₁) = G.map g₂.op (x τ₂)
  rw [← hk₀]
  erw [op_comp, G.map_comp, ConcreteCategory.comp_apply, h1, cochain_transport 𝒰 G x hσ₁]
  erw [← ConcreteCategory.comp_apply, ← G.map_comp, ← ConcreteCategory.comp_apply, ← G.map_comp]
  rw [← op_comp, ← op_comp, Category.assoc, hk₁]

end WeilConjectures.Etale.Cech
end

end
