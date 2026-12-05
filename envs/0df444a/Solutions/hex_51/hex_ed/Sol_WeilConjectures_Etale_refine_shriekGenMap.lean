-- Prove2me | solution 1 for WeilConjectures.Etale.refine_shriekGenMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:00.674954+00:00
-- url     : https://prove2.me/submissions/14098054-74f6-466b-a49a-7e2c941db019

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.refine_shriekGenMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

/-- Vanishing and factorizations of generator maps survive refinement -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U W₀ U₂ U' : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (h : U₂ ⟶ W₀) [AlgebraicGeometry.Etale h] (t : U' ⟶ U₂)
    [AlgebraicGeometry.Etale t] {C : Type*} [Category C] [HasZeroMorphisms C]
    (H : SmallEtaleAbelianSheaf U ⥤ C) (ν : ℕ) :
    (H.map (shriekGenMap ℓ a h ν) = 0 → H.map (shriekGenMap ℓ a (t ≫ h) ν) = 0) ∧
      ∀ (L : C) (α : H.obj (shriekGen ℓ (h ≫ a) ν) ⟶ L) (β : L ⟶ H.obj (shriekGen ℓ a ν)),
        α ≫ β = H.map (shriekGenMap ℓ a h ν) →
          ∃ α' : H.obj (shriekGen ℓ ((t ≫ h) ≫ a) ν) ⟶ L,
            α' ≫ β = H.map (shriekGenMap ℓ a (t ≫ h) ν) := by
  have e := congrArg H.map (shriekGenMap_comp_eq ℓ a h t ν)
  rw [Functor.map_comp, Functor.map_comp] at e
  refine ⟨fun h0 ↦ ?_, fun L α β hαβ ↦ ⟨H.map (reassocMap ℓ a h t ν) ≫
    H.map (shriekGenMap ℓ (h ≫ a) t ν) ≫ α, ?_⟩⟩
  · rw [e, h0, Limits.comp_zero, Limits.comp_zero]
  · rw [e]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hαβ)))

end WeilConjectures.Etale
end

end
