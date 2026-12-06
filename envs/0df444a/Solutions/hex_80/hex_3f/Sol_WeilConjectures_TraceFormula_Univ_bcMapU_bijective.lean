-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.bcMapU_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:42:19.282271+00:00
-- url     : https://prove2.me/submissions/31861e6c-d407-4f4f-a815-e5184e3c70fb

import Mathlib
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.bcMapU_bijective`

Elementary (base change along a surjective ring map with principal kernel); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula

universe u u' v v' w w'

section BaseChange

variable {R : Type u} {A : Type u'} [CommRing R] [CommRing A] (σ : R →+* A)

lemma bcMapU_tmul {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module A N] (g : M →ₛₗ[σ] N) (a : A) (x : M) :
    letI := σ.toAlgebra; bcMapU σ g (a ⊗ₜ x) = a • g x := rfl

variable {σ}

/-- **Base change** in arbitrary universes: a surjective `σ`-semilinear map with kernel in `c • M`, where `σ c = 0`,
induces a bijection `A ⊗[R] M → N`. -/
theorem _root_.solution {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module A N] (hσ : Function.Surjective σ) {c : R} (hc : σ c = 0)
    (g : M →ₛₗ[σ] N) (hs : Function.Surjective g) (hk : ∀ x, g x = 0 → ∃ y, x = c • y) :
    Function.Bijective (bcMapU σ g) := by
  let := σ.toAlgebra
  have one_tmul : ∀ t : A ⊗[R] M, ∃ x : M, t = 1 ⊗ₜ x := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
    | tmul a x =>
      obtain ⟨b, rfl⟩ := hσ a
      refine ⟨b • x, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add s t hs ht =>
      obtain ⟨x, rfl⟩ := hs
      obtain ⟨y, rfl⟩ := ht
      exact ⟨x + y, (TensorProduct.tmul_add _ _ _).symm⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := one_tmul t
    rw [bcMapU_tmul, one_smul] at ht
    obtain ⟨y, rfl⟩ := hk x ht
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change σ c ⊗ₜ y = 0
    rw [hc, TensorProduct.zero_tmul]
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨1 ⊗ₜ x, by rw [bcMapU_tmul, one_smul]⟩

end BaseChange

end WeilConjectures.TraceFormula.Univ
