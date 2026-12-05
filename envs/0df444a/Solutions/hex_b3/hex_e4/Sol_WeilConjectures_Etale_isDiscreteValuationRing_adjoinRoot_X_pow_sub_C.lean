-- Prove2me | solution 1 for WeilConjectures.Etale.isDiscreteValuationRing_adjoinRoot_X_pow_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:44:15.84018+00:00
-- url     : https://prove2.me/submissions/1632a1f1-7412-4bad-9514-ea011cf34379

import Mathlib
import Theorems.hex_01.hex_19.Thm_WeilConjectures_Etale_eq_span_root_of_isMaximal
import Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C
import Theorems.hex_68.hex_da.Thm_WeilConjectures_Etale_isLocalRing_adjoinRoot_X_pow_sub_C

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isDiscreteValuationRing_adjoinRoot_X_pow_sub_C`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)

omit [IsDomain A] [IsDiscreteValuationRing A] in
private lemma root_pow_eq' (n : ℕ) (c : A) :
    AdjoinRoot.root (X ^ n - C c) ^ n = AdjoinRoot.of _ c := by
  have := AdjoinRoot.eval₂_root (X ^ n - C c)
  simpa [sub_eq_zero] using this

include hπ he in

/-- $A[x]/(x^e-\pi)$ is a discrete valuation ring with uniformizer $x$ -/
theorem _root_.solution :
    letI := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
    letI := isLocalRing_adjoinRoot_X_pow_sub_C π hπ e he
    IsDiscreteValuationRing (AdjoinRoot (X ^ e - C π)) ∧
      maximalIdeal (AdjoinRoot (X ^ e - C π)) = Ideal.span {AdjoinRoot.root (X ^ e - C π)} := by
  let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
  let _ := isLocalRing_adjoinRoot_X_pow_sub_C π hπ e he
  have hmono : (X ^ e - C π : A[X]).Monic := monic_X_pow_sub_C π he.ne'
  have : Module.Finite A (AdjoinRoot (X ^ e - C π)) := hmono.finite_adjoinRoot
  have : IsNoetherianRing (AdjoinRoot (X ^ e - C π)) :=
    IsNoetherianRing.of_finite A _
  have hm : maximalIdeal (AdjoinRoot (X ^ e - C π)) = Ideal.span {AdjoinRoot.root _} :=
    eq_span_root_of_isMaximal π hπ e he _
  refine ⟨?_, hm⟩
  have hnf : ¬ IsField (AdjoinRoot (X ^ e - C π)) := by
    intro hF
    have h0 := IsLocalRing.isField_iff_maximalIdeal_eq.1 hF
    rw [hm, Ideal.span_singleton_eq_bot] at h0
    have : AdjoinRoot.of (X ^ e - C π) π = 0 := by rw [← root_pow_eq', h0, zero_pow he.ne']
    have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (f := X ^ e - C π)
      (by rw [degree_X_pow_sub_C he]; exact_mod_cast he.ne')
    exact hπ.ne_zero (hinj (by rw [this, map_zero]))
  have hP : (maximalIdeal (AdjoinRoot (X ^ e - C π))).IsPrincipal := ⟨⟨_, hm⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (AdjoinRoot (X ^ e - C π)) hnf).out 0 4).2 hP

end WeilConjectures.Etale

end
