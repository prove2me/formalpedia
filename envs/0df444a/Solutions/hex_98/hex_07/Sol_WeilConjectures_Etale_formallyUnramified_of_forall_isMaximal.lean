-- Prove2me | solution 1 for WeilConjectures.Etale.formallyUnramified_of_forall_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:34.859826+00:00
-- url     : https://prove2.me/submissions/29a68aa9-9907-42b3-a7ef-2078afff84bd

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.formallyUnramified_of_forall_isMaximal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing Polynomial TensorProduct KaehlerDifferential

namespace WeilConjectures.Etale

/-- Formal unramifiedness can be checked at maximal ideals -/
theorem _root_.solution {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (h : ∀ (m : Ideal A) [m.IsMaximal], Algebra.IsUnramifiedAt R m) :
    Algebra.FormallyUnramified R A := by
  rw [Algebra.formallyUnramified_iff_forall]
  intro q
  by_contra hq
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.1 q.2.ne_top
  have hq' : q ∈ Module.support A (Ω[A⁄R]) := by
    have : q ∉ Algebra.unramifiedLocus R A := hq
    rwa [Algebra.unramifiedLocus_eq_compl_support, Set.notMem_compl_iff] at this
  have hm' := Module.mem_support_mono (q := ⟨m, hm.isPrime⟩) hqm hq'
  have : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.unramifiedLocus R A := h m
  rw [Algebra.unramifiedLocus_eq_compl_support] at this
  exact this hm'

end WeilConjectures.Etale

end
