-- Prove2me | solution 1 for WeilConjectures.Etale.isUnit_mk_of_isUnit_mk_radical
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:07.075235+00:00
-- url     : https://prove2.me/submissions/b5d4f772-8492-4381-a6bc-7665902b2082

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnit_mk_of_isUnit_mk_radical`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- Units modulo $\sqrt I$ are units modulo $I$ -/
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) (y : R)
    (h : IsUnit (Ideal.Quotient.mk I.radical y)) : IsUnit (Ideal.Quotient.mk I y) := by
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (R ⧸ I.radical)ˣ).val
  have h1 : y * v - 1 ∈ I.radical := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hv, map_one, IsUnit.mul_val_inv,
      sub_self]
  obtain ⟨n, hn⟩ := h1
  have hnil : IsNilpotent (Ideal.Quotient.mk I (y * v - 1)) :=
    ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  have hu : IsUnit (Ideal.Quotient.mk I (y * v)) := by
    have := hnil.isUnit_one_add
    rwa [map_sub, map_one, add_sub_cancel] at this
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

end WeilConjectures.Etale
end

end
