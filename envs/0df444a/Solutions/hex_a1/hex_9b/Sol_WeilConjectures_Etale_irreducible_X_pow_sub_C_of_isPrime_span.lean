-- Prove2me | solution 1 for WeilConjectures.Etale.irreducible_X_pow_sub_C_of_isPrime_span
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:39.213653+00:00
-- url     : https://prove2.me/submissions/95c377d2-722c-445b-a031-dc8404b08456

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.irreducible_X_pow_sub_C_of_isPrime_span`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- $X^n-\varpi$ is irreducible when $(\varpi)$ is prime -/
theorem _root_.solution {D : Type} [CommRing D] [IsDomain D] (ϖ : D)
    (n : ℕ) (hn : 0 < n) (hprime : (Ideal.span {ϖ}).IsPrime) (h0 : ϖ ≠ 0) :
    Irreducible (X ^ n - C ϖ : D[X]) := by
  have hmonic : (X ^ n - C ϖ : D[X]).Monic := monic_X_pow_sub_C ϖ hn.ne'
  refine irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ hmonic.isPrimitive
  · rw [hmonic.leadingCoeff]
    exact fun h ↦ hprime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · intro k hk
    rw [degree_X_pow_sub_C hn, Nat.cast_lt] at hk
    rw [coeff_sub, coeff_X_pow, if_neg hk.ne, zero_sub, coeff_C]
    split_ifs
    · exact neg_mem (Ideal.mem_span_singleton_self ϖ)
    · rw [neg_zero]; exact Ideal.zero_mem _
  · rw [degree_X_pow_sub_C hn]
    exact_mod_cast hn
  · rw [coeff_sub, coeff_X_pow, if_neg hn.ne, zero_sub, coeff_C_zero, Ideal.span_singleton_pow,
      neg_mem_iff, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 : ϖ * (1 - ϖ * c) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_two, ← hc, sub_self]
    have h2 : ϖ * c = 1 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h h0
      · exact (sub_eq_zero.mp h).symm
    exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self ϖ)
      (isUnit_iff_exists_inv.mpr ⟨c, h2⟩))

end WeilConjectures.Etale
end

end
