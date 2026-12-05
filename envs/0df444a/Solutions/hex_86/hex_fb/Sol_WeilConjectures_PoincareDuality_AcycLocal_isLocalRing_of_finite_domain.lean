-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.isLocalRing_of_finite_domain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:28.751938+00:00
-- url     : https://prove2.me/submissions/b2a07f55-dfbf-4032-9313-7ad52027dd24

import Mathlib
import Definitions.hex_de.hex_20.Def_WeilConjectures_Etale_HenselianFinite
import Theorems.hex_ba.hex_12.Thm_WeilConjectures_Etale_HenselPair_exists_completeOrthogonalIdempotents_finite
import Theorems.hex_83.hex_58.Thm_WeilConjectures_Etale_HenselPair_exists_root_of_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.isLocalRing_of_finite_domain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v w

section Root

variable {A : Type u} [CommRing A] [HenselianLocalRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem henselianRing_of_finite : HenselianRing B ((maximalIdeal A).map (algebraMap A B)) where
  jac := map_maximalIdeal_le_jacobson
  is_henselian f hf a₀ h₁ h₂ := exists_root_of_finite f hf a₀ h₁ h₂

variable (A B) in

theorem exists_henselian_local_factors :
    ∃ (n : ℕ) (ε : Fin n → B), CompleteOrthogonalIdempotents ε ∧
      ∀ i, (Nontrivial (B ⧸ Ideal.span {1 - ε i}) → IsLocalRing (B ⧸ Ideal.span {1 - ε i})) ∧
        HenselianRing (B ⧸ Ideal.span {1 - ε i})
          ((maximalIdeal A).map (algebraMap A (B ⧸ Ideal.span {1 - ε i}))) := by
  obtain ⟨n, ε, hε, hmax⟩ := exists_completeOrthogonalIdempotents_finite (A := A) B
  refine ⟨n, ε, hε, fun i ↦ ⟨fun _ ↦ isLocalRing_quotient_factor (hmax i), ?_⟩⟩
  have : Module.Finite A (B ⧸ Ideal.span {1 - ε i}) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A _).toLinearMap Ideal.Quotient.mk_surjective
  exact henselianRing_of_finite

end Root

end WeilConjectures.Etale.HenselPair
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

/-- Finite domains over a henselian local ring are local -/
theorem _root_.solution {A₁ B : Type} [CommRing A₁] [HenselianLocalRing A₁] [CommRing B]
    [IsDomain B] [Algebra A₁ B] [Module.Finite A₁ B] : IsLocalRing B := by
  obtain ⟨m, ε, hε, hloc⟩ := WeilConjectures.Etale.HenselPair.exists_henselian_local_factors A₁ B
  obtain ⟨i, hi⟩ : ∃ i, ε i ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hε.complete
    rw [Finset.sum_eq_zero (fun i _ ↦ h i)] at h1
    exact zero_ne_one h1
  have h1 : ε i = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1 (hε.idem i)).resolve_left hi
  have hspan : Ideal.span {1 - ε i} = ⊥ := by
    rw [h1, sub_self, Ideal.span_singleton_eq_bot]
  haveI : Nontrivial (B ⧸ Ideal.span {1 - ε i}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [hspan]; exact bot_ne_top)
  haveI := (hloc i).1 this
  let e : B ⧸ Ideal.span {1 - ε i} ≃+* B := (Ideal.quotEquivOfEq hspan).trans (RingEquiv.quotientBot B)
  exact IsLocalRing.of_surjective' e.toRingHom e.surjective

end WeilConjectures.PoincareDuality.AcycLocal
end

end
