-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_atPrime_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:52.597064+00:00
-- url     : https://prove2.me/submissions/5d8d5c33-e0a3-4fb5-aae3-cbec652a6763

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_atPrime_of_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- Localization at equal primes -/
theorem _root_.solution {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (P m : Ideal R) [hP : P.IsPrime] [hm : m.IsPrime] (h : P = m)
    (hT : IsLocalization.AtPrime T P) : IsLocalization.AtPrime T m := by
  subst h
  exact hT

end WeilConjectures.Etale
end

end
