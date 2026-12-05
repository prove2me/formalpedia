-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.constLocally_of_clopens
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:16.164496+00:00
-- url     : https://prove2.me/submissions/2a1307db-0463-4e22-8563-4eb5b77ab5a6

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Theorems.hex_f0.hex_83.Thm_WeilConjectures_Etale_LocConstU_H0Equiv_pullbackH

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.constLocally_of_clopens`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [instance] EtNbhd.etale

section Local

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)
  (Λ : Ab.{1})

/-- Degree-zero classes become constant if clopens die -/
theorem _root_.solution [Finite (ToType Λ)] (h : ClopensDieLocally t f a) :
    ConstLocally t f a Λ := by
  intro N x
  set F := LocConstU.H0Equiv (fib t (N.u ≫ f)) Λ x
  let e := Finite.equivFin Λ
  obtain ⟨U', w, hw, l', hl', hC'⟩ := h N _ (fun i ↦ F ⁻¹' {e.symm i})
    (fun i ↦ F.isLocallyConstant.isClopen_fiber _)
  have hC : ∀ v₀ : Λ, (fibMap t (N.u ≫ f) w) ⁻¹' (F ⁻¹' {v₀}) = ∅ ∨
      (fibMap t (N.u ≫ f) w) ⁻¹' (F ⁻¹' {v₀}) = Set.univ := fun v₀ ↦ by
    simpa using hC' (e v₀)
  refine ⟨U', w, hw, l', hl', ?_⟩
  set φ := fibMap t (N.u ≫ f) w

  have hconst : ∃ v₀ : Λ, ∀ y, F (φ y) = v₀ := by
    by_cases hY : Nonempty (fib t (w ≫ N.u ≫ f))
    · obtain ⟨y₀⟩ := hY
      refine ⟨F (φ y₀), fun y ↦ ?_⟩
      rcases hC (F (φ y₀)) with h0 | h1
      · exact absurd (show y₀ ∈ φ ⁻¹' (F ⁻¹' {F (φ y₀)}) from rfl) (by rw [h0]; exact id)
      · have : y ∈ φ ⁻¹' (F ⁻¹' {F (φ y₀)}) := by rw [h1]; trivial
        exact this
    · exact ⟨0, fun y ↦ absurd ⟨y⟩ hY⟩
  obtain ⟨v₀, hv₀⟩ := hconst
  refine ⟨(LocConstU.H0Equiv (Spec (.of K)) Λ).symm (LocallyConstant.const _ v₀), ?_⟩
  apply (LocConstU.H0Equiv (fib t (w ≫ N.u ≫ f)) Λ).injective
  rw [LocConstU.H0Equiv_pullbackH, LocConstU.H0Equiv_pullbackH, AddEquiv.apply_symm_apply]
  ext y
  exact hv₀ y

end Local

section Milnor

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

end Milnor

section Kummer

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

end Kummer

end WeilConjectures.PoincareDuality.AcycLocal
end

end
