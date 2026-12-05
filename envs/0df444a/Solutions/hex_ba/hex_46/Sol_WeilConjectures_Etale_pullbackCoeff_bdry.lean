-- Prove2me | solution 1 for WeilConjectures.Etale.pullbackCoeff_bdry
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:28:16.34319+00:00
-- url     : https://prove2.me/submissions/2b082d02-6379-45c9-882f-99c441e80cb8

import Mathlib
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullbackCoeff_bdry`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)

variable {S : ShortComplex (SmallEtaleAbelianSheaf Y)} {S' : ShortComplex (SmallEtaleAbelianSheaf Y')}
  (hS : S.ShortExact) (hS' : S'.ShortExact)
  (β₁ : S.X₁ ⟶ (smallEtalePushforward g).obj S'.X₁) (β₂ : S.X₂ ⟶ (smallEtalePushforward g).obj S'.X₂)
  (β₃ : S.X₃ ⟶ (smallEtalePushforward g).obj S'.X₃)
  (h₁₂ : S.f ≫ β₂ = β₁ ≫ (smallEtalePushforward g).map S'.f)
  (h₂₃ : S.g ≫ β₃ = β₂ ≫ (smallEtalePushforward g).map S'.g)

include h₁₂ h₂₃ in

/-- Pullback of cohomology along a morphism of short exact sequences commutes with connecting maps -/
theorem _root_.solution (i : ℕ) (e : S.X₃.H i) :
    pullbackCoeff g β₁ (i + 1) (bdry hS i e) = bdry hS' i (pullbackCoeff g β₃ i e) := by
  have hnat := (hS.map_of_exact (smallEtalePullback g)).extClass_naturality hS'
    (flatMap g β₁ β₂ β₃ h₁₂ h₂₃)
  simp only [flatMap_τ₁, flatMap_τ₃] at hnat
  change (Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift ℤ))).inv).comp
      ((Ext.mapExactFunctor (smallEtalePullback g) (e.comp hS.extClass rfl)).comp
        (Ext.mk₀ (flat g β₁)) (add_zero _)) (zero_add _) =
    ((Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift ℤ))).inv).comp
      ((Ext.mapExactFunctor (smallEtalePullback g) e).comp (Ext.mk₀ (flat g β₃)) (add_zero i))
      (zero_add i)).comp hS'.extClass rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  have key : ∀ (E₁ : Ext.{u + 1} ((smallEtalePullback g).obj S.X₃) ((smallEtalePullback g).obj S.X₁) 1),
      E₁.comp (Ext.mk₀ (flat g β₁)) (add_zero 1) = (Ext.mk₀ (flat g β₃)).comp hS'.extClass (zero_add 1) →
      (Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift ℤ))).inv).comp
        (((Ext.mapExactFunctor (smallEtalePullback g) e).comp E₁ rfl).comp
          (Ext.mk₀ (flat g β₁)) (add_zero _)) (zero_add _) =
      ((Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift ℤ))).inv).comp
        ((Ext.mapExactFunctor (smallEtalePullback g) e).comp (Ext.mk₀ (flat g β₃)) (add_zero i))
        (zero_add i)).comp hS'.extClass rfl := by
    intro E₁ h
    rw [Ext.comp_assoc_of_third_deg_zero, h,
      ← Ext.comp_assoc (a₁ := i) (a₂ := 0) (a₃ := 1) _ _ _ (add_zero i) (zero_add 1) (by lia),
      Ext.comp_assoc (a₁ := 0) (a₂ := i) (a₃ := 1) _ _ _ (zero_add i) rfl (by lia)]
  exact key _ hnat

end WeilConjectures.Etale
end

end
