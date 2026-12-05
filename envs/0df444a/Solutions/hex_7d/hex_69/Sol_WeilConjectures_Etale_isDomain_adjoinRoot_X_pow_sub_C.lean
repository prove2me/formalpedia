-- Prove2me | solution 1 for WeilConjectures.Etale.isDomain_adjoinRoot_X_pow_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:54.262666+00:00
-- url     : https://prove2.me/submissions/c2110471-b6c6-4198-bdfb-a472e177a73d

import Mathlib
import Theorems.hex_23.hex_42.Thm_WeilConjectures_Etale_prime_X_pow_sub_C_of_irreducible

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isDomain_adjoinRoot_X_pow_sub_C`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)

include hπ he in
/-- $A[x]/(x^e-\pi)$ is a domain -/
theorem _root_.solution : IsDomain (AdjoinRoot (X ^ e - C π)) :=
  AdjoinRoot.isDomain_of_prime (prime_X_pow_sub_C_of_irreducible π hπ e he)

end WeilConjectures.Etale

end
