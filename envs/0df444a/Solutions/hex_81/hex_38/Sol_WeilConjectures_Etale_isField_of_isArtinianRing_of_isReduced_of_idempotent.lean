-- Prove2me | solution 1 for WeilConjectures.Etale.isField_of_isArtinianRing_of_isReduced_of_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:46.111831+00:00
-- url     : https://prove2.me/submissions/4ab17a3c-4ada-4f1e-98ab-0063e23f79ea

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isField_of_isArtinianRing_of_isReduced_of_idempotent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- A reduced artinian ring without nontrivial idempotents is a field -/
theorem _root_.solution {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsReduced A] [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField A := by
  classical
  have : IsLocalRing A := by
    obtain ⟨I0, hI0⟩ := Ideal.exists_maximal A
    refine IsLocalRing.of_unique_max_ideal ⟨I0, hI0, fun J hJ => ?_⟩
    by_contra hne
    let i0 : MaximalSpectrum A := ⟨I0, hI0⟩
    let j : MaximalSpectrum A := ⟨J, hJ⟩
    have hij : j ≠ i0 := fun h => hne (congrArg MaximalSpectrum.asIdeal h)
    let x : ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal := Pi.single i0 1
    set e := (IsArtinianRing.equivPi A).symm x
    have he : IsIdempotentElem e := by
      show e * e = e
      rw [← map_mul]
      congr 1
      simp only [x, ← Pi.single_mul, mul_one]
    have hval : ∀ m, IsArtinianRing.equivPi A e m = x m := fun m => by
      simp only [e, AlgEquiv.apply_symm_apply]
    haveI : I0.IsMaximal := hI0
    haveI : J.IsMaximal := hJ
    rcases h e he with h0 | h1
    · have := hval i0
      rw [h0, map_zero] at this
      simp only [x, Pi.single_eq_same] at this
      exact zero_ne_one this
    · have := hval j
      rw [h1, map_one] at this
      simp only [x, Pi.single_eq_of_ne hij] at this
      exact one_ne_zero this
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing A

end WeilConjectures.Etale

end
