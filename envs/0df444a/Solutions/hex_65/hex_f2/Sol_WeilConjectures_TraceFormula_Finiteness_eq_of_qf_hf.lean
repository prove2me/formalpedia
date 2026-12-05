-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.eq_of_qf_hf
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:07.082201+00:00
-- url     : https://prove2.me/submissions/888a2ac3-fb21-4ca0-beff-4dc8823d7e78

import Mathlib
import Definitions.hex_24.hex_69.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr2
import Theorems.hex_d5.hex_91.Thm_WeilConjectures_TraceFormula_Finiteness_eq_of_idem_residue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.eq_of_qf_hf`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}

variable {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

/-- Maps to the descended cover are determined by two invariants -/
theorem _root_.solution (hx : IsFrame x) {Y : Z.Etale} (τ₁ τ₂ : Y ⟶ obj θ (S ⊗[R] Cf hx))
    (hq : τ₁ ≫ qf hx = τ₂ ≫ qf hx) (hh : ∀ y, hf hx (τ₁.left y) = hf hx (τ₂.left y)) :
    τ₁ = τ₂ := by
  have hS : ∀ s : S, (ringOf τ₁.left).hom (s ⊗ₜ 1) = (ringOf τ₂.left).hom (s ⊗ₜ 1) := by
    intro s
    have e1 := ringOf_qf hx τ₁ s
    have e2 := ringOf_qf hx τ₂ s
    have e3 : (τ₁ ≫ qf hx).left = (τ₂ ≫ qf hx).left := congrArg (fun k ↦ k.left) hq
    rw [← e1, ← e2, e3]
  have hI : ∀ a, (ringOf τ₁.left).hom (famf hx a) = (ringOf τ₂.left).hom (famf hx a) := by
    intro a
    have hid : IsIdempotentElem (famf hx a) := (isOrth_famf hx).idem a
    refine eq_of_idem_residue (hid.map _) (hid.map _) fun y ↦ ?_
    rw [← ptMap_eq_resid, ← ptMap_eq_resid, ptMap_famf, ptMap_famf, hh]
  have key : ringOf τ₁.left = ringOf τ₂.left := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    rw [eq_sum_famf hx t, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_mul, hI, hS]
  apply MorphismProperty.Over.Hom.ext
  calc τ₁.left = _ := eq_toSpecΓ_comp _
    _ = Y.left.toSpecΓ ≫ Spec.map (ringOf τ₂.left) := by rw [key]
    _ = τ₂.left := (eq_toSpecΓ_comp _).symm

end WeilConjectures.TraceFormula.Finiteness
end

end
